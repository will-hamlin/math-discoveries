"""Finite checks of the growth law for d ordered diagrams. Python 3.10+."""

from __future__ import annotations

import argparse
from collections import defaultdict
from functools import cache
from itertools import combinations
from math import comb, isqrt

from check import grow_side, join, partitions, predecessors, rank, tri


def cost(d, r):
    """The conjectured minimum number of cells for a given score."""
    a, b = divmod(r, d)
    return d * tri(a) + (a+1) * b


@cache
def best(d, q):
    """Optimize by splitting off the first side, without using the cost formula."""
    if d == 1:
        return (isqrt(8*q+1)-1)//2
    return max(best(1, n) + best(d-1, q-n) for n in range(q+1))


def vertices(d, q):
    """Generate all maximizers from the possible sizes of the first side."""
    r = best(d, q)
    if d == 1:
        for rows in partitions(q, r, q):
            yield (rows,)
        return
    for n in range(q+1):
        a = best(1, n)
        if a + best(d-1, q-n) == r:
            for x in partitions(n, a, n):
                for other in vertices(d-1, q-n):
                    yield (x,) + other


def graph(d, q):
    r = best(d, q)
    if not cost(d, r) <= q < cost(d, r+1):
        raise ValueError("Maximum score disagrees with the formula")
    v = set(vertices(d, q))
    lowers = defaultdict(list)
    for x in v:
        if rank(x) != r or sum(map(sum, x)) != q:
            raise ValueError("Invalid vertex")
        for p in predecessors(x):
            lowers[p].append(x)
    regular, extra = set(), set()
    for p, ends in lowers.items():
        for x, y in combinations(ends, 2):
            e = frozenset((x, y))
            if rank(p) == r:
                regular.add(e)
            elif rank(p) == r-1 and rank(join(x, y)) == r+1:
                extra.add(e)
            else:
                raise ValueError("Incorrect exceptional edge classification")
    if not regular.isdisjoint(extra):
        raise ValueError("Ambiguous classification")
    return v, regular, extra


def grow(x):
    return tuple(map(grow_side, x))


def check(d, q):
    r = best(d, q)
    later = q + r + d
    v, regular, extra = graph(d, q)
    w, stable, other = graph(d, later)
    if best(d, later) != r+d or len(v) != len(w) or {grow(x) for x in v} != w:
        raise ValueError("Failed vertex bijection")
    if other or {frozenset(map(grow, e)) for e in regular} != stable:
        raise ValueError("Regular connections did not match exactly")
    n = r+1
    diff = 0
    if q+1 == cost(d, n):
        diff = comb(d, n % d) * (comb(n, 2) - max(0, n-d))
    if len(extra) != diff:
        raise ValueError("Wrong edge drop")
    return later, len(v), len(regular) + diff, len(stable)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sides", type=int, default=5)
    parser.add_argument("--through", type=int, default=16)
    args = parser.parse_args()
    if args.sides < 1 or args.through < 0:
        parser.error("Use --sides >= 1 and --through >= 0")
    count = 0
    for d in range(1, args.sides+1):
        for q in range(args.through+1):
            check(d, q)
            count += 1
    print(f"Verified {count} transitions for d = 1..{args.sides}, q = 0..{args.through}.")
    for d in (2, 3, 4):
        q = d + 1
        for _ in range(3):
            later, v, before, after = check(d, q)
            print(f"{d} sides, {q} -> {later} cells: {v} vertices, {before} -> {after} edges")
            q = later


if __name__ == "__main__":
    main()
