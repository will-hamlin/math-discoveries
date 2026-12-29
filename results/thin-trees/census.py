"""Generate trees from their centroids and evaluate rooted forests."""
from collections import Counter
from functools import cache
from pathlib import Path
import argparse
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent/"tree-values"))
import forest
import literal


@cache
def size(tree):
    return 1+sum(map(size, tree))


@cache
def rooted(n):
    """All unordered rooted trees of order n."""
    if n == 1:
        return ((),)
    return tuple(grow(n-1, n-1, n-1))


def grow(n, max_count, cap, least=1):
    """Sorted branches with n vertices in total. Sort by size, then by shape."""
    if n == 0:
        yield ()
        return
    if max_count == 0 or max_count*cap < n or n < least:
        return
    for i in range(least, min(cap, n)+1):
        for tail in grow(n-i, max_count-1, cap, i):
            for t in rooted(i):
                if tail and size(tail[0]) == i and t > tail[0]:
                    continue
                yield (t,)+tail


def trees(n):
    for limbs in grow(n-1, n-1, n//2):
        # In a tie, either end of the central edge works. Keep one ordering.
        if limbs and 2*size(limbs[-1]) == n and limbs[:-1] > limbs[-1]:
            continue
        yield limbs


def edges(tree):
    result = []

    def add(row, v):
        for a in row:
            k = len(result)+1
            result.append((v, k))
            add(a, k)
    add(tree, 0)
    return result


def scores(row, parent=None):
    up = () if parent is None else (parent,)
    yield forest.score(tuple(sorted(row+up)))
    for i, child in enumerate(row):
        yield from scores(child, tuple(sorted(row[:i]+row[i+1:]+up)))


def survey(limit):
    """One row for all trees, then one for those with degree at most three."""
    for n in range(1, limit+1):
        all_trees, thin = Counter(), Counter()
        for tree in trees(n):
            values = tuple(scores(tree))
            k = literal.mex(set(values))
            all_trees[k] += 1
            pairs = edges(tree)
            degrees = Counter(i for pair in pairs for i in pair)
            if max(degrees.values(), default=0) <= 3:
                thin[k] += 1
                assert max(values) < 8
            if k >= 8:
                assert n == 16 and k == 8
                assert literal.solve(literal.graph(n, pairs)) == (k, values)
        yield (n, *(all_trees[j] for j in range(9)))
        yield (n, *(thin[j] for j in range(9)))


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("limit", type=int, choices=range(1, 17), nargs="?", default=16)
    args = ap.parse_args()
    for row in survey(args.limit):
        print(*row, flush=True)


if __name__ == "__main__":
    main()
