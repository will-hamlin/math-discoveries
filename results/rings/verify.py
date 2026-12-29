"""Check ring periods, labeled endpoints and literal game trees."""

import argparse
import re
from collections import Counter
from pathlib import Path

from rings import Ring, indices, minimum_period, realize, shape

HERE = Path(__file__).resolve().parent


def periods(maximum):
    # Agreement with the independently specified answer words in Lean.
    lean = "\n".join((HERE / "lean" / (name + ".lean")).read_text(encoding="utf-8")
                     for name in ("Small", "Seven", "Eight", "Nine", "Ten"))
    formal = {int(i): int(w, 16) for i, w in re.findall(
        r"def word(\d+) : Nat := (0x[0-9a-f]+)", lean)}
    assert set(formal) == set(range(1, 11))
    table = [tuple(map(int, line.split())) for line in
             (HERE / "periods.txt").read_text(encoding="ascii").splitlines()]
    assert [row[0] for row in table] == list(range(1, 25))
    for m, p, wins in table[:maximum]:
        g = Ring(m)
        word = g.cycle(p)
        assert minimum_period(word) == len(word) == p
        assert sum(word) == wins
        assert word[-3:] == bytes([1, 0, 0])
        assert not any(word[:m-1]) and p >= m+2
        if m in formal:
            bits = sum(1 << i for i, b in enumerate(word[1:] + word[:1]) if b)
            assert formal[m] == bits
        if m <= 6:
            for n in range(1, p + 1):
                assert g.opening(n) == word[n-1]
                assert g.opening(n + p * 10**25) == word[n-1]
        print(f"{m} seats: period {p:,}, {wins:,} first-player wins.", flush=True)


def sub(x):
    """Nonempty subsets in descending order."""
    a = x
    while a:
        yield a
        a = (a - 1) & x


def all_pairs(m):
    """Test every realization count against direct sets of labels."""
    full = (1 << m) - 1
    targets = Ring(m).triples
    up = {x: [y for y in range(1, full + 1) if y & x == x] for x in range(1, full + 1)}
    down = {x: list(sub(x)) for x in range(1, full + 1)}
    total = 0
    for a in range(1, full + 1):
        for b in range(1, full + 1):
            for left, xs in enumerate((up[a], down[a])):
                for right, ys in enumerate((up[b], down[b])):
                    counts = Counter(shape(x, y) for x in xs for y in ys)
                    for t in targets:
                        ways, example = realize(m, a, b, t, left, right)
                        assert ways == counts[t], (m, a, b, t, left, right)
                        if ways:
                            assert example[0] in xs and example[1] in ys and shape(*example) == t
                        else:
                            assert example is None
                        total += 1
    return total


def labeled_layers(m):
    """Use individual label sets and forbid the three kinds of entry.

    No orbit compression, negative layer or ordering of the triples is used.
    At d=1 solve the one common room directly.
    """
    g = Ring(m)
    full = g.full
    masks = list(range(1, full + 1))
    pairs = {(x, y) for x in masks for y in masks}
    up = {x: [y for y in masks if y & x == x] for x in masks}
    down = {x: [y for y in masks if y & x == y] for x in masks}
    older, recent = None, {(full, full)}
    p = len(g.cycle())
    for d in range(1, p + 1):
        if d == 1:
            allowed = {(x, y) for x, y in pairs if x | y != full}
        else:
            forbidden = set()
            for x, y in recent:
                forbidden.update((a, b) for a in up[x] for b in down[y])
                forbidden.update((a, b) for a in down[x] for b in up[y])
            for x, y in older:
                forbidden.update((a, b) for a in up[x] for b in up[y])
            allowed = pairs - forbidden
        maximum = {(x, y) for x, y in allowed if not any(
            (a != x or b != y) and (a, b) in allowed for a in up[x] for b in up[y]
        )}
        older, recent = recent, maximum
        _, _, layer, live = g.layers(d)
        for a, b in pairs:
            code = 1 << g.index[shape(a, b)]
            assert bool(layer & code) == ((a, b) in maximum)
            assert bool(live & code) == ((a, b) in allowed)
        diagonal = max((x.bit_count() for x in masks if (x, x) in allowed), default=0)
        assert diagonal == g.tied(live)
    return p * len(pairs)


def literal(m, n):
    """Enumerate every possible turn from the graph's occupied vertices."""
    g = Ring(m)
    size = n*m
    neighbors = [0] * size
    for x in range(size):
        room, seat = divmod(x, m)
        for y in range(size):
            j, k = divmod(y, m)
            if x != y and (j == room or (seat == k and (j-room) % n in (1, n-1))):
                neighbors[x] |= 1 << y
    outcomes = {}
    moves = 0

    def win(old):
        nonlocal moves
        if old in outcomes:
            return outcomes[old]
        available = 0
        for j in indices(old):
            available |= neighbors[j]
        winners = []
        for add in sub(available & ~old):
            moves += 1
            if not win(old | add):
                winners.append(add)
        board = tuple((old >> (m*i)) & ((1 << m)-1) for i in range(n))
        assert g.losing(board) == (not winners), (m, n, board)
        ways, reply = g.options(board)
        assert ways == len(winners), (m, n, board, ways, winners)
        if ways:
            mask = sum(x << (m*i) for i, x in enumerate(reply))
            assert mask in winners
            assert mask.bit_count() == min(x.bit_count() for x in winners)
        else:
            assert reply is None
        outcomes[old] = bool(winners)
        return bool(winners)

    for i in range(size):
        assert win(1 << i) != g.opening(n)
    return len(outcomes), moves


def puzzle():
    """Directly list all replies to A1 in seven rooms."""
    g = Ring(4)
    board = [1, 0, 0, 0, 0, 0, 0]
    additions = [(0, 2), (0, 4), (0, 8), (1, 1), (6, 1)]
    success = []
    for s in range(1, 32):
        new = board.copy()
        for j in indices(s):
            i, x = additions[j]
            new[i] |= x
        if g.losing(new):
            success.append(s)
    assert success == [9, 10, 12, 17, 18, 20]
    assert g.options(board)[0] == 6
    assert [g.opening(n) for n in (6, 7, 8)] == [True, False, True]
    for invalid in ([], [0, 0], [16], [-1], [1, 0, 1, 0], [2, 4, 0], [1, 2, 4]):
        try:
            g.options(invalid)
        except ValueError:
            continue
        raise AssertionError(invalid)


def main(full, stop):
    if not __debug__:
        raise SystemExit("Run without -O")
    puzzle()
    periods(stop)
    pairs = sum(all_pairs(m) for m in range(1, 7 if full else 5))
    labels = sum(labeled_layers(m) for m in range(1, 6 if full else 5))
    print(f"Checked {pairs:,} realization counts and {labels:,} labeled endpoint pairs.",
          flush=True)
    boards = states = moves = 0
    for m in range(1, 9):
        for n in range(1, min(12, (16 if full else 12)//m)+1):
            s, t = literal(m, n)
            boards += 1
            states += s
            moves += t
    print(f"Literal play agrees on {boards} boards, {states:,} positions and {moves:,} moves.")
    print("Counts, minimum winning sizes, period witnesses and the seven-room puzzle passed.")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--full", action="store_true")
    cli.add_argument("--through", type=int, choices=range(1, 21),
                     help="verify periods through this many seats, inclusive")
    args = cli.parse_args()
    main(args.full, args.through or (16 if args.full else 12))
