"""LinkStones on a ring of matched cliques. Only the standard library is used.

    python -B rings.py 4 6
    python -B rings.py 4 8 --board 0 1 7 4 0 0 0 0
    python -B rings.py 5 --period

Mask i has bit j set when the seat with label j is taken in room i.
A returned move contains just the new stones.
"""

import argparse
from functools import lru_cache
from itertools import count
from math import comb


def indices(mask):
    """Yield set bit indices from low to high."""
    while mask:
        flag = mask & -mask
        yield flag.bit_length() - 1
        mask ^= flag


def shape(x, y):
    return x.bit_count(), y.bit_count(), (x & y).bit_count()


def fits(source, target):
    """Can both sets be enlarged to an assignment of the target sizes?"""
    a, b, c = source
    x, y, z = target
    return a <= x and b <= y and c <= z and a + b - c <= x + y - z


def complement(m, triple, left, right):
    """Reverse either coordinate's inclusion test by complementing that set."""
    x, y, z = triple
    if left:
        x, z = m - x, y - z
    if right:
        y, z = m - y, x - z
    return x, y, z


def take(mask, n):
    if n < 0 or n > mask.bit_count():
        raise ValueError("Not enough seats")
    result = 0
    for _ in range(n):
        result |= mask & -mask
        mask &= mask - 1
    return result


def realize(m, a, b, target, left=False, right=False):
    """Count and construct pairs in one orbit satisfying two inclusions.

    The two flags tell which ends enter an empty room and hence must
    shrink. After complementing those coordinates both sets must grow.
    """
    full = (1 << m) - 1
    x, y, z = complement(m, target, left, right)
    if left:
        a ^= full
    if right:
        b ^= full
    if not fits(shape(a, b), (x, y, z)):
        return 0, None
    shared, u, v, blank = a & b, a & ~b, b & ~a, full & ~(a | b)
    c, l, r, e = map(int.bit_count, (shared, u, v, blank))
    # Keep i left-only and j right-only labels in their original classes.
    # The surplus must join the intersection. Fill the three deficits
    # from the untouched labels. These choices count different moves.
    total = 0
    pair = None
    for i in range(min(x - z, l), -1, -1):
        for j in range(min(y - z, r), -1, -1):
            need_x, need_y = x - z - i, y - z - j
            need_z = z - c - (l - i) - (r - j)
            if need_z < 0 or need_x + need_y + need_z > e:
                continue
            total += (comb(l, i) * comb(r, j) * comb(e, need_x)
                      * comb(e - need_x, need_y) * comb(e - need_x - need_y, need_z))
            if pair is None:
                x_only, y_only = take(u, i), take(v, j)
                both = shared | (u ^ x_only) | (v ^ y_only)
                first = take(blank, need_x)
                second = take(blank ^ first, need_y)
                both |= take(blank ^ first ^ second, need_z)
                new_a, new_b = x_only | first | both, y_only | second | both
                pair = (new_a ^ (full if left else 0), new_b ^ (full if right else 0))
    if pair is None:
        raise ArithmeticError("The inclusion test and the construction disagree")
    return total, pair


def minimum_period(values):
    """Shortest block whose repetitions give the nonempty finite word."""
    if not values:
        raise ValueError("Need at least one answer")
    size = len(values)
    current = size
    rest = size
    factor = 2
    while rest > 1:
        if factor * factor > rest:
            factor = rest
        if rest % factor == 0:
            while rest % factor == 0:
                rest //= factor
            while current % factor == 0:
                skip = current // factor
                if any(values[i] != values[i - skip] for i in range(skip, size)):
                    break
                current = skip
        factor += 1
    return current


def locate(board):
    """Return the length and two endpoints of the single empty gap."""
    n = len(board)
    if not n or not any(board):
        raise ValueError("Put down the first stone before asking for a reply")
    # The occupied vertices must induce a connected graph. This also
    # suffices, since a spanning tree can be grown one seat per turn.
    breaks = sum(bool(a and b and not (a & b)) for a, b in zip(board, board[1:] + board[:1]))
    if all(board):
        if breaks > 1:
            raise ValueError("Occupied rooms are disconnected")
        return 0, None, None
    if breaks:
        raise ValueError("Neighboring occupied rooms must share a taken label")
    ends = [i for i, a in enumerate(board) if a and not board[(i + 1) % n]]
    if len(ends) != 1:
        raise ValueError("The occupied rooms must form an arc")
    left = ends[0]
    d = board.count(0)
    return d, left, (left + d + 1) % n


class Ring:
    """Only (|A|, |B|, |A intersection B|) matters, with order retained."""

    def __init__(self, m):
        if not isinstance(m, int) or m <= 0:
            raise ValueError("Use a positive capacity")
        self.m = m
        self.full = (1 << m) - 1
        self.triples = tuple(
            (a, b, c) for a in range(1, m + 1) for b in range(1, m + 1)
            for c in range(max(0, a + b - m), min(a, b) + 1)
        )
        self.index = {t: i for i, t in enumerate(self.triples)}
        self.world = (1 << len(self.triples)) - 1
        self.diagonal = sum(1 << self.index[k, k, k] for k in range(1, m + 1))
        negative = sum(1 << self.index[k, m - k, 0] for k in range(1, m))
        self.seed = (negative, 1 << self.index[m, m, m])
        # Compare all four region sizes indirectly. Complementing the second
        # set turns the mixed order into ordinary inclusion. Compute rows
        # only when used. Each mask is a set of orbit indices.
        self.mixed = tuple(complement(m, x, False, True) for x in self.triples)
        self._up, self._down, self._cross = {}, {}, {}
        self.layers = lru_cache(maxsize=256)(self._layers)

    def _ordinary(self, i):
        a = self.triples[i]
        return sum(1 << j for j, b in enumerate(self.triples) if fits(a, b))

    def _lower(self, i):
        a = self.triples[i]
        return sum(1 << j for j, b in enumerate(self.triples[:i+1]) if fits(b, a))

    def _opposite(self, i):
        a = self.mixed[i]
        return sum(1 << j for j, b in enumerate(self.mixed) if fits(a, b) or fits(b, a))

    def step(self, older, recent):
        blocked = 0
        for j in indices(older):
            if j not in self._up:
                self._up[j] = self._ordinary(j)
            blocked |= self._up[j]
        for j in indices(recent):
            if j not in self._cross:
                self._cross[j] = self._opposite(j)
            blocked |= self._cross[j]
        eligible = self.world & ~blocked
        # Any strict enlargement has a larger index. Remove an entire
        # lower ideal at a time, keeping only its maximal representative.
        todo, layer = eligible, 0
        while todo:
            j = todo.bit_length() - 1
            layer |= 1 << j
            if j not in self._down:
                self._down[j] = self._lower(j)
            todo &= ~self._down[j]
        return layer, eligible

    def _layers(self, d):
        """For d>=1 return F[d-2], F[d-1], F[d] and eligible pairs at d."""
        if not isinstance(d, int) or d < 1:
            raise ValueError("Expected a nonempty gap")
        u, v = self.seed
        k = 1
        while True:
            w, live = self.step(u, v)
            if k == d:
                return u, v, w, live
            u, v = v, w
            if (u, v) == self.seed:
                d = (d - 1) % k + 1
                k = 1
            else:
                k += 1

    def tied(self, live):
        """Largest available diagonal size, or 0 when all are excluded."""
        common = live & self.diagonal
        return self.triples[common.bit_length() - 1][0] if common else 0

    def opening(self, n):
        if not isinstance(n, int) or n < 1:
            raise ValueError("Use a positive ring length")
        if n == 1:
            return self.m == 1
        return self.tied(self.layers(n - 1)[3]) == 1

    def cycle(self, limit=None):
        """Return all answers at lengths 1 through the first frame return.

        For large capacities the word can be very long. The independent
        C++ checker uses bounded memory instead.
        """
        u, v = self.seed
        word = bytearray([self.m == 1])
        for d in count(1):
            if limit is not None and d > limit:
                raise ValueError("No return within the supplied limit")
            w, live = self.step(u, v)
            win = self.tied(live) == 1
            u, v = v, w
            if (u, v) == self.seed:
                if win != word[0]:
                    raise ArithmeticError("The answer at one room did not repeat")
                return word
            word.append(win)

    def validate(self, board):
        if any(not isinstance(x, int) or not 0 <= x <= self.full for x in board):
            raise ValueError("A mask contains a seat outside this room")
        return locate(board)

    def losing(self, board):
        """True means that the player to move cannot win against perfect play."""
        d, l, r = self.validate(board)
        if not d:
            return all(x == self.full for x in board)
        if any(x not in (0, self.full) and i not in (l, r) for i, x in enumerate(board)):
            return False
        _, _, layer, live = self.layers(d)
        if l == r:
            return board[l].bit_count() == self.tied(live)
        index = self.index[shape(board[l], board[r])]
        return bool(layer >> index & 1)

    def options(self, board):
        """Count all winning moves and return a smallest one, or (0, None)."""
        d, l, r = self.validate(board)
        n = len(board)
        a_full = self.full
        if not d:
            move = tuple(a_full ^ x for x in board)
            return (1, move) if any(move) else (0, None)
        oldest, prior, layer, live = self.layers(d)
        a, b = board[l], board[r]
        filled = [a_full if x else 0 for x in board]
        total, best, cost = 0, None, None

        def add(next_board, ways):
            nonlocal total, best, cost
            move = tuple(x ^ y for x, y in zip(board, next_board))
            size = sum(x.bit_count() for x in move)
            if not size:
                if ways != 1:
                    raise ArithmeticError("A pass cannot have multiple realizations")
                return
            total += ways
            if cost is None or size < cost:
                best, cost = move, size

        def try_layer(targets, left, right):
            for j in indices(targets):
                ways, pair = realize(self.m, a, b, self.triples[j], left, right)
                if ways:
                    after = filled.copy()
                    after[(l + left) % n], after[(r - right) % n] = pair
                    add(after, ways)

        if l == r:
            extra = self.tied(live) - a.bit_count()
            if extra > 0:
                after = filled.copy()
                after[l] = a | take(a_full ^ a, extra)
                add(after, comb(self.m - a.bit_count(), extra))
        else:
            try_layer(layer, False, False)
        if d == 1:
            if a | b == a_full:
                add([a_full] * n, 1)
        else:
            try_layer(prior, True, False)
            try_layer(prior, False, True)
            try_layer(oldest, True, True)
        return total, best


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("capacity", type=int)
    cli.add_argument("rooms", type=int, nargs="?")
    cli.add_argument("--board", nargs="+", type=lambda x: int(x, 0), metavar="MASK")
    cli.add_argument("--period", action="store_true")
    cli.add_argument("--limit", type=int, help="maximum number of recurrence steps for --period")
    args = cli.parse_args()
    try:
        ring = Ring(args.capacity)
        if args.period:
            if args.rooms is not None or args.board is not None:
                cli.error("Use --period by itself")
            word = ring.cycle(args.limit)
            p = minimum_period(word)
            print("Least period:", p)
            print("First-player wins:", sum(word[:p]))
            if p <= 2000:
                print("Winning lengths in the first period:",
                      [i+1 for i, x in enumerate(word[:p]) if x])
        elif not args.rooms or args.rooms < 1:
            cli.error("Supply a positive number of rooms")
        elif args.board is None:
            print("First player wins" if ring.opening(args.rooms) else "Second player wins")
        else:
            if len(args.board) != args.rooms:
                cli.error("Supply one mask per room")
            ways, move = ring.options(args.board)
            print("Winning moves:", ways)
            if move:
                print("A smallest winning move:", *move)
    except ValueError as exc:
        cli.error(str(exc))


if __name__ == "__main__":
    main()
