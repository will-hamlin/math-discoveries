"""Independent finite checks of Lyudogovskiy's Conjecture 6.1. Python 3.10+."""

from __future__ import annotations

import argparse
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations
from math import isqrt

Partition = tuple[int, ...]
Pair = tuple[Partition, Partition]


def tri(n):
    return n * (n + 1) // 2


@cache
def partitions(total: int, distinct: int, ceiling: int) -> tuple[Partition, ...]:
    """Enumerate by largest row length and its multiplicity, with no diagram labels."""
    if distinct == 0:
        return ((),) if total == 0 else ()
    possible = total - tri(distinct - 1)
    result = []
    for length in range(distinct, min(ceiling, possible) + 1):
        for copies in range(1, possible // length + 1):
            smaller = total - copies * length
            for rest in partitions(smaller, distinct - 1, min(length - 1, smaller)):
                result.append((length,) * copies + rest)
    return tuple(result)


def vertices(q: int):
    r = isqrt(4*q + 1) - 1
    for a in range(r + 1):
        b = r - a
        for n in range(tri(a), q - tri(b) + 1):
            for left in partitions(n, a, n):
                for right in partitions(q - n, b, q - n):
                    yield left, right


def corners(rows: Partition):
    """Delete the last cell in each eligible row, one at a time."""
    for i, length in enumerate(rows):
        if i + 1 == len(rows) or rows[i+1] < length:
            tail = (length-1,) if length > 1 else ()
            yield rows[:i] + tail + rows[i+1:]


def predecessors(diagrams):
    for i, rows in enumerate(diagrams):
        for smaller in corners(rows):
            yield diagrams[:i] + (smaller,) + diagrams[i+1:]


def residual(rows: Partition):
    counts = Counter(rows)
    lengths = list(counts) + [0]
    d = len(counts)
    gaps, repeats = [], []
    for i, length in enumerate(counts):
        gaps.extend([i+1] * (length - lengths[i+1] - 1))
        repeats.extend([d-i] * (counts[length] - 1))
    return tuple(reversed(gaps)), tuple(repeats)


def label(pair: Pair, k: int):
    return len(set(pair[0])) - k, (*residual(pair[0]), *residual(pair[1]))


def rank(pair):
    return sum(len(set(rows)) for rows in pair)


def grow_side(rows: Partition) -> Partition:
    """Lengthen the first row of each size, leave the repeats, add a singleton."""
    result = [n + (i == 0 or rows[i-1] != n) for i, n in enumerate(rows)]
    return tuple(sorted(result + [1], reverse=True))


def join(v, w):
    """Superimpose two diagrams aligned at their upper left corners."""
    return tuple(tuple(map(max, a + (0,)*max(0, len(b)-len(a)),
                           b + (0,)*max(0, len(a)-len(b)))) for a, b in zip(v, w))


def graph(q: int, k: int):
    """Compare actual one-box moves with the proposed graph on labels."""
    pairs = sorted(vertices(q), key=lambda v: label(v, k))
    labels = [label(v, k) for v in pairs]
    if len(set(labels)) != len(pairs):
        raise ValueError("The vertex labels collide")
    r = isqrt(4*q + 1) - 1
    bottoms = defaultdict(list)
    abstract = defaultdict(list)
    for i, v in enumerate(pairs):
        grown = tuple(grow_side(side) for side in v)
        if (rank(grown) != r + 2 or sum(map(sum, grown)) != q + r + 2
                or label(grown, k + 1) != labels[i]):
            raise ValueError("Growth did not preserve the labels")
        for p in predecessors(v):
            bottoms[p].append(i)
        j, residuals = labels[i]
        for p in predecessors(residuals):
            abstract[j, p].append(i)
    ordinary, extra = set(), set()
    for p, ids in bottoms.items():
        if len(ids) < 2:
            continue
        if rank(p) == r:
            ordinary.update(combinations(ids, 2))
        elif rank(p) == r - 1:
            for i, j in combinations(ids, 2):
                if rank(join(pairs[i], pairs[j])) != r+1:
                    raise ValueError("Failed union property")
                extra.add((i, j))
        else:
            raise ValueError("Unexpected predecessor")
    predicted = {e for ids in abstract.values() for e in combinations(ids, 2)}
    if ordinary != predicted or not ordinary.isdisjoint(extra):
        raise ValueError("Incorrect graph on residual labels")
    if sum(len(ids)*(len(ids)-1)//2 for ids in bottoms.values()) != len(ordinary)+len(extra):
        raise ValueError("Duplicate edge")
    return labels, ordinary, extra


def direct_check(limit: int = 16):
    """For small totals, start from *all* pairs and compare cells directly."""
    @cache
    def every(n, largest):
        if not n:
            return ((),)
        return tuple((a,) + rest for a in range(1, min(n, largest)+1)
                     for rest in every(n-a, a))

    def cells(pair):
        return {(side, i, j) for side, rows in enumerate(pair)
                for i, length in enumerate(rows) for j in range(length)}

    for q in range(1, limit+1):
        everyone = [(a, b) for n in range(q+1) for a in every(n, n)
                    for b in every(q-n, q-n)]
        best = max(map(rank, everyone))
        vs = {p for p in everyone if rank(p) == best}
        if vs != set(vertices(q)):
            raise ValueError("Vertex sets disagree")
        for x, y in combinations(vs, 2):
            by_cells = len(cells(x) ^ cells(y)) == 2
            by_deletion = bool(set(predecessors(x)).intersection(predecessors(y)))
            if by_cells != by_deletion:
                raise ValueError("Adjacency disagrees with the literal cell rule")


def verify(family, h, count):
    square = family == "square"
    k0 = h + int(square)
    baseline = None
    totals = []
    for k in range(k0, k0 + count):
        q = k * (k if square else k+1) + h
        labels, ordinary, extra = graph(q, k)
        if baseline is None:
            baseline = labels, ordinary
        elif baseline != (labels, ordinary):
            raise ValueError(f"Graph changed at {family}, h={h}, k={k}")
        expected = 2*h*h+h+1 if square else 4*h*h-2*h+2
        if len(extra) != (expected if k == k0 else 0):
            raise ValueError(f"Wrong difference at {family}, h={h}, k={k}")
        totals.append(len(ordinary)+len(extra))
    return len(labels), totals[0], totals[1], totals[0]-totals[1]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--through", type=int, default=6, help="largest h to check")
    parser.add_argument("--levels", type=int, default=3, help="k values per h, including the boundary")
    args = parser.parse_args()
    if args.through < 0 or args.levels < 2:
        parser.error("Use --through >= 0 and --levels >= 2")
    direct_check()
    print("Direct cell comparison passed for q = 1 through 16.")
    print("family   h    vertices    first     stable    difference")
    for h in range(args.through + 1):
        for family in ["square", "product"]:
            # The product family with h=0 starts inside the stable range.
            if family == "product" and h == 0:
                if any(graph(k*(k+1), k) != ([(0, ((), (), (), ()))], set(), set())
                       for k in range(1, args.levels+1)):
                    raise ValueError("Unexpected graph at product offset zero")
                continue
            n, early, later, delta = verify(family, h, args.levels)
            print(f"{family:<8} {h:<3} {n:>9} {early:>10} {later:>10} {delta:>10}", flush=True)
    print(f"All checks passed at {args.levels} consecutive levels per family and offset.")


if __name__ == "__main__":
    main()
