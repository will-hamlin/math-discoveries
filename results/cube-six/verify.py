"""Replay the six-dimensional LinkStones strategy using only the standard library.

A bit is set for each currently unavailable, unoccupied vertex. On positions
with no spare, this mask also determines the playable vertices. The rows in
positions.txt and additional.txt are claimed to lose. Verify them in order.
"""

from itertools import permutations
from pathlib import Path

ALL = (1 << 64) - 1
EVEN = sum(1 << i for i in range(64) if i.bit_count() % 2 == 0)
HERE = Path(__file__).resolve().parent


def bits(x):
    while x:
        p = x & -x
        yield p.bit_length() - 1
        x ^= p


def subsets(x):
    """All nonempty subsets, in descending numerical order."""
    a = x
    while a:
        yield a
        a = (a - 1) & x


# Flipping coordinate j swaps adjacent runs of 2**j bits.
FLIPS = [(d, sum(1 << i for i in range(64) if not i & d)) for d in (1, 2, 4, 8, 16, 32)]


def near(v):
    result = 0
    for d, mask in FLIPS:
        result |= (v & mask) << d | (v >> d) & mask
    return result


def border(w):
    return near(w) & ~w


# The first two turns occupy zero and all six of its neighbors.
BALL = 1 | near(1)
PUZZLE = ALL ^ (BALL | border(BALL))


def play(w, b, m):
    """New hidden set, or None if this legal move leaves a spare."""
    exposed = w & near(m)
    v = w ^ exposed
    next_playable = (b ^ m) | exposed
    return None if next_playable & ~near(v) else v


def move_to(w, b, t):
    """The only possible move from w to t without leaving a spare."""
    m = b & ~near(t)
    return m if m and play(w, b, m) == t else 0


def challenges(w):
    """Every legal move not leaving a spare, once each.

    If enumerating newly exposed sets is cheaper, use that route. A move
    exposing an isolated hidden vertex gives a spare and can be skipped.
    """
    b = border(w)
    active = b & ~near(w & ~near(w))
    exposable = w & near(active)
    if active.bit_count() <= exposable.bit_count():
        for m in subsets(active):
            v = play(w, b, m)
            if v is not None:
                yield m, v
    else:
        for x in subsets(exposable):
            v = w ^ x
            m = move_to(w, b, v)
            if m:
                yield m, v


def relabel(w, p):
    return sum(1 << p[i] for i in bits(w))


def coordinate_maps():
    for p in permutations(range(6)):
        yield [sum(1 << p[j] for j in bits(i)) for i in range(64)]


def orbit(w, maps):
    """Coordinate permutations followed by bit flips preserve adjacency."""
    for a in {relabel(w, p) for p in maps}:
        entries = tuple(bits(a))
        for t in range(64):
            yield sum(1 << (i ^ t) for i in entries)


def end_move(w, b):
    """Try to leave an independent hidden set, starting with either parity."""
    fixed = w & ~near(b)
    for side in (EVEN, ALL ^ EVEN):
        first = w & side & ~near(fixed)
        target = first | (w & ~side & ~near(first))
        m = move_to(w, b, target)
        if m and not target & near(target):
            return m
    return 0


def options(w, prior, *, order=None):
    # Index by required subset and coverage. Each bit names a candidate.
    # At a successor v we need t contained in v, and v contained in t union N(t).
    targets = sorted((t for t in prior if not t & ~w), key=order)
    reject_in = [0] * 64
    reject_out = [0] * 64
    for i, t in enumerate(targets):
        for a in bits(w & ~(t | near(t))):
            reject_in[a] |= 1 << i
        for a in bits(t):
            reject_out[a] |= 1 << i

    def reply(v):
        b = border(v)
        r = end_move(v, b)
        if r:
            return r, 0
        candidates = (1 << len(targets)) - 1
        for a in bits(v):
            candidates &= ~reject_in[a]
        for a in bits(w ^ v):
            candidates &= ~reject_out[a]
        for i in bits(candidates):
            t = targets[i]
            r = move_to(v, b, t)
            if r:
                return r, t
        raise ValueError(f"No reply at {w:016x} -> {v:016x}")

    return reply


def verify_opening(root, maps):
    """Open at zero. Fill remaining neighbors and one already playable pair."""
    units = near(1)
    copies = {relabel(root, p) for p in maps}
    for second in subsets(units):
        new = near(second) & ~(units | 1)
        if not new:
            raise ValueError("No playable pair")
        for i in bits(new):
            third = (units ^ second) | (1 << i)
            before = 1 | second
            if not third or third & ~border(before):
                raise ValueError("Illegal third move")
            occupied = before | third
            b = border(occupied)
            w = ALL ^ (occupied | b)
            if w not in copies or b & ~near(w):
                raise ValueError("Wrong position after turn three")


def setup(k):
    """A representative position after k neighbors were chosen on turn two."""
    return 1 | sum(1 << (1 << j) for j in range(k))


def pictures():
    """All labeled copies of the winning eight-stone shape."""
    for c in range(64):
        ball = (1 << c) | near(1 << c)
        for d in bits(border(ball)):
            yield ball | (1 << d)


def verify_turns(root, maps, prior):
    """Check every subset for each size of the second turn.

    Coordinate permutations preserve all possible third moves. They take
    any second move of size k to the one used here. With five neighbors
    taken, the last one is a spare. Include that vertex in the boundary.
    """
    targets = set(pictures())
    if len(targets) != 64 * 15 or any(
        t > ALL or t.bit_count() != 8 for t in targets
    ):
        raise ValueError("Wrong ball-plus-one shapes")
    orbit_masks = set(orbit(root, maps))
    if {ALL ^ (t | border(t)) for t in targets} != orbit_masks:
        raise ValueError("The shapes do not match the proved position")
    for k, expected in enumerate((10, 11, 12, 14, 15, 15), 1):
        s = setup(k)
        b = border(s)
        w = ALL ^ (s | b)
        reply = options(w, prior)
        wins = spares = answers = 0
        for m in subsets(b):
            v = play(w, b, m)
            if s | m in targets:
                if v not in orbit_masks:
                    raise ValueError("A proposed winning shape is not a proved loss")
                wins += 1
            elif v is None:
                spares += 1
            else:
                r, _ = reply(v)
                c = border(v)
                t = play(v, c, r)
                if not r or r & ~c or t is None or (t & near(t) and t not in prior):
                    raise ValueError("Missing reply to a third move")
                answers += 1
        if wins != expected:
            raise ValueError(f"Wrong number of wins with {k} neighbors")
        if k == 6 and (spares, answers) != (26653, 6099):
            raise ValueError("Incorrect puzzle breakdown")
        print(f"Turn two took {k}: {wins} winning moves, {spares:,} leave a spare, "
              f"{answers:,} have other refutations.")
        yield wins, spares, answers


def read_masks(path):
    rows = [int(h, 16) for h in path.read_text(encoding="ascii").split()]
    if not rows or not all(0 < w <= ALL for w in rows):
        raise ValueError("Invalid hidden mask")
    return rows


def verify(path=HERE / "positions.txt", extra=HERE / "additional.txt", *, verbose=False):
    base = read_masks(path)
    rows = base + read_masks(extra)
    for i in range(64):
        expected = sum(1 << j for j in range(64) if (i ^ j).bit_count() == 1)
        if near(1 << i) != expected:
            raise ValueError("Wrong neighbor map")
    maps = list(coordinate_maps())
    verify_opening(base[-1], maps)
    prior = set()
    total = 0
    for i, w in enumerate(rows, 1):
        reply = options(w, prior)
        count = referred = 0
        for m, v in challenges(w):
            r, t = reply(v)
            count += 1
            referred += bool(t)
            if not r or r & ~border(v):
                raise ValueError("Illegal reply")
            actual = play(v, border(v), r)
            if actual is None or (actual & near(actual) and actual not in prior):
                raise ValueError("Reply does not reach a proved loss")
        if verbose:
            print(f"{i:2}  {w:016x}  {count:6} challenges, {referred:6} use earlier rows")
        prior.update(orbit(w, maps))
        total += count
        if i == len(base):
            print(f"Opening proof: {len(base)} positions, {total:,} challenges, "
                  f"{count:,} at the eight-stone position.")
    print(f"Full classification: {len(rows)} losing positions, {total:,} challenges.")
    results = tuple(verify_turns(base[-1], maps, prior))
    print("First player wins from every opening on Q6.")
    return total, results


if __name__ == "__main__":
    verify(verbose=True)
