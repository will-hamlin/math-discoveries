"""Check the game tree, extension bounds, fixed tails and optional catalogue."""

import argparse
import hashlib
from collections import Counter
from functools import cache
from itertools import combinations_with_replacement

from tails import minimum_period, orbit, profile, step


def moves(board):
    """Cuts with the poison excluded. Row lengths run from largest to smallest."""
    for i, row in enumerate(board):
        for t in range(int(i == 0), row):
            yield board[:i] + (t,) + tuple(min(t, v) for v in board[i+1:])


@cache
def loses(board):
    return not any(loses(child) for child in moves(board))


def direct(n):
    return {x[::-1] for x in combinations_with_replacement(range(n+1), 4)
            if x[-1] and loses(x[::-1])}


def by_absolute_lengths(n, cutoff):
    """Use absolute lengths and ordinary sets, rebuilding each history from scratch.

    This checker has no bit masks, shifted state, or cycle detection.
    """
    table = {}
    for b in range(n + 1):
        for c in range(min(b, cutoff) + 1):
            for d in range(c + 1):
                older = [table[t, min(c, t), min(d, t)] for t in range(b)]
                if any(val == t for t, val in enumerate(older)):
                    table[b, c, d] = None
                    continue
                blocked = set(older)
                blocked.update(table[b, t, min(d, t)] for t in range(c))
                blocked.update(table[b, c, t] for t in range(d))
                a = max(b, 1)
                while a in blocked:
                    a += 1
                table[b, c, d] = a
    return table


def scan(n, cutoff):
    state = ((0,),)
    for b in range(n + 1):
        state, outputs = step(state, cutoff, first=(b == 0))
        for c, row in enumerate(outputs):
            for d, g in enumerate(row):
                yield b, c, d, g


def check_small(n):
    p = direct(n)
    assert p == {(b+g, b, c, d) for b, c, d, g in scan(n, n)
                 if g >= 0 and b+g <= n}
    assert len(p) == 332 and (2, 2, 2, 1) in p
    for i in range(4):
        assert len({x[:i] + x[i+1:] for x in p}) == len(p)
    assert all(a <= b+c+d+1 for a, b, c, d in p)
    assert all(b+1 != a or c == 0 for a, b, c, d in p)
    assert all((a, a-1, 0, 0) in p for a in range(1, n+1))
    assert all((9, 8, 6, d) not in p and (9, 8, 0, 0) in moves((9, 8, 6, d))
               for d in range(7))
    counts = Counter(a for a, b, c, d in p)
    strict = Counter(a for a, b, c, d in p if a > b > c > 0)
    assert counts[2] == 3 and counts[10] == 21
    for a in range(3, n + 1):
        assert 4 * counts[a] <= a*a + 8
        assert 4 * strict[a] <= (a-2)**2
        assert 4 * counts[a] < (a+1)*(a+2)
        assert 4 * strict[a] < (a-1)*(a-2)
    print(f"Direct play and tail recursion agree through width {n} on {len(p)} losing boards.")


def check_orbits():
    # Two independent representations of every output through more than two cycles.
    absolute = by_absolute_lengths(270, 11)
    seen = 0
    for b, c, d, gap in scan(270, 11):
        target = absolute[b, c, d]
        assert (gap == -1 if target is None else gap == target-b)
        assert gap <= c+d+1
        seen += 1
    assert seen == len(absolute)
    assert profile(3) == (8, 1, 1)
    assert orbit(3)[2][8][3] == (-1, -1, 3, -1)
    assert profile(4) == (8, 2, 2)
    assert orbit(4)[2][8][4] == (-1, -1, 2, 3, 4)
    assert orbit(4)[2][9][4] == (-1, -1, 4, 5, 6)
    start, period, outputs = orbit(11)
    assert (start, period) == (68, 96)
    word = [3 in col[11] for col in outputs[start:]]
    assert len(word) == 96 and minimum_period(word) == 96
    assert word[(121-start) % 96] and not word[(233-start) % 96]
    assert absolute[121, 11, 6] == 124
    assert all(absolute[233, 11, d] != 236 for d in range(12))
    assert profile(11) == (68, 96, 96)
    print(f"Rebuilt {seen:,} tail entries. At c=11 the full state repeats from 68 to 164.")
    print("Gap 3 has least eventual period 96. A shift by 112 changes the answer at b=121.")


def median_at(hist, index):
    for d, count in enumerate(hist):
        if index < count:
            return d
        index -= count
    raise ValueError("empty slice")


def catalogue():
    """The published v2 reference uses widths 200 through 500 here.

    Normalize the reference CSV to a,count,round(2*a*median_r3),family with
    ASCII commas and a final LF for every row. See STATUS.md for the source.
    """
    hist = [[0]*(a+1) for a in range(501)]
    for b, c, d, g in scan(500, 500):
        if g >= 0 and b+g <= 500:
            hist[b+g][d] += 1
    assert sum(map(sum, hist)) == 4_316_097
    rows = []
    for a in range(200, 501):
        seq = hist[a]
        n = sum(seq)
        d2 = median_at(seq, (n-1)//2) + median_at(seq, n//2)
        family = "HIGH" if 100*d2 > 42*a else "LOW"
        rows.append(f"{a},{n},{d2},{family}\n")
    digest = hashlib.sha256("".join(rows).encode("ascii")).hexdigest()
    assert digest == "a2f9a6aec06a5d7c101db6dd7d1138c8b517f3bbc309135ace78da70d708470a", digest
    print("4,316,097 boards through width 500. All 301 counts, medians and classifications match.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions for verification.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--catalogue", action="store_true",
                        help="also reconstruct the published statistics through width 500")
    args = parser.parse_args()
    check_small(18)
    check_orbits()
    if args.catalogue:
        catalogue()
