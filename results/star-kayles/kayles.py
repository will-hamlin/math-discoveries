"""Graphical Nim on s spokes and an n-edge tail, both nonnegative.

    python -B kayles.py 6 58
    python -B kayles.py 6 1000000000006
    python -B kayles.py 1000 123456789

Spokes are interchangeable. Tail edges are numbered from the center.
"""
import argparse
from functools import cache
from math import comb


def mex(options):
    v = 0
    while v in options:
        v += 1
    return v


def rows(max_s, max_n):
    """Compute directly. Includes the path as row 0."""
    data = []
    center = [set() for _ in range(max_n + 1)]
    for s in range(max_s + 1):
        row = [s]
        data.append(row)
        k = data[0]
        for n in range(1, max_n + 1):
            center[n].add(s ^ k[n-1])
            opts = {row[i] ^ k[n-i-d] for d in (1, 2) for i in range(n-d+1)}
            row.append(mex(opts | center[n]))
            center[n].add(row[n])
    return data


def loses(s, n):
    """The exact first-player loss criterion, also for the empty board."""
    if min(s, n) < 0:
        raise ValueError("The spoke count and path length must be nonnegative")
    if s == 6:
        return n in (34, 43, 46) or (n >= 70 and n % 12 == 10)
    return n in {0: (0,), 2: (7, 10, 19, 31), 3: (6, 18, 22, 30),
                 4: (12, 16, 24, 29, 36), 5: (23, 28, 35)}.get(s, ())


@cache
def small():
    return rows(7, 297)


def value(s, n):
    """The exact value for s up to 7, and for every bare star."""
    if min(s, n) < 0:
        raise ValueError("Negative size")
    if n == 0:
        return s
    if s > 7:
        raise ValueError("Only the winner is tabulated for larger stars")
    i = n if n < 286 else 286 + (n - 286) % 12
    return small()[s][i]


def cuts(s, n):
    """All winning moves for s <= 7, compressed into families.

    A family (center, r, d, count) leaves r spokes and cuts d initial
    tail edges (0 or 1). A family (tail, i, d, count) cuts d edges
    after i, i+12, ..., i+12*(count-1) surviving initial edges.
    """
    if not 0 <= s <= 7 or n < 0:
        raise ValueError("Use at most seven spokes and a nonnegative tail")
    for r in range(s):
        if not value(r, n):
            yield ("center", r, 0, comb(s, r))
    if not n:
        return
    k = value(0, n-1)
    if k <= s:
        yield ("center", k, 1, comb(s, k))
    for d in (1, 2):
        # The d=1, i=0 cut was counted at the center.
        lo = int(d == 1)
        hi = n-d
        for i in range(lo, min(hi+1, 286)):
            if value(s, i) == value(0, hi-i):
                yield ("tail", i, d, 1)
        # Both pieces are periodic on this interval.
        end = hi-71
        for i in range(286, min(end+1, 298)):
            if value(s, i) == value(0, hi-i):
                yield ("tail", i, d, (end-i)//12+1)
        for i in range(max(286, end+1), hi+1):
            if value(s, i) == value(0, hi-i):
                yield ("tail", i, d, 1)


def winning_move(s, n):
    """Return one representative, also for large stars."""
    if loses(s, n):
        return None
    if s >= 8:
        return ("center", value(0, n-1) if n else 0, int(n > 0))
    return next(cuts(s, n))[:3]


def describe(s, move):
    kind, r, d = move
    if kind == "tail":
        return f"Cut tail edge {r+1}" + (f" and edge {r+2}." if d == 2 else ".")
    parts = []
    if d:
        parts.append("the first tail edge")
    if s > r:
        parts.append(f"{s-r} spoke" + ("s" if s-r > 1 else ""))
    return "Cut " + " and ".join(parts) + "."


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("spokes", type=int)
    parser.add_argument("tail", type=int)
    args = parser.parse_args()
    s, n = args.spokes, args.tail
    if min(s, n) < 0:
        parser.error("Use nonnegative sizes")
    move = winning_move(s, n)
    print("Winner:", "Player 1" if move else "Player 2")
    if move:
        print(describe(s, move))
    if s <= 7:
        print("Game value:", value(s, n))
        print("Winning moves:", sum(x[3] for x in cuts(s, n)))
        print("Legal moves:", (2**(s+1)-1+2*(n-1)) if n else 2**s-1)


if __name__ == "__main__":
    main()
