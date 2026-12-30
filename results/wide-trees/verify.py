"""Independent finite checks for the degree and opening-score theorems."""
import argparse
from functools import cache
from itertools import product


# From the small witnesses in thin-trees, indexed by blank value.
SAMPLES = [
    [(0, 1)],
    [],
    [(0, 1), (0, 2), (0, 3), (3, 4)],
    [(0, 1), (0, 2), (0, 4), (2, 3), (4, 5), (4, 6)],
    [(0, 1), (0, 3), (0, 6), (1, 2), (3, 4), (3, 5), (6, 7), (7, 8)],
    [(0, 1), (0, 2), (0, 5), (2, 3), (3, 4), (5, 6), (6, 7), (7, 8)],
    [(0, 1), (0, 2), (0, 6), (2, 3), (3, 4), (4, 5), (6, 7), (6, 8), (8, 9), (8, 10)],
    [(0, 1), (0, 2), (0, 7), (2, 3), (2, 4), (4, 5), (4, 6), (7, 8), (8, 9), (9, 10), (9, 11), (11, 12), (11, 13)],
    [(0, 1), (0, 5), (0, 10), (1, 2), (2, 3), (2, 4), (5, 6), (5, 7), (7, 8), (8, 9), (10, 11), (11, 12), (12, 13), (12, 14), (14, 15)],
]
LABELS = [5, 1, 4, 0, 0, 6, 0, 0, 2, 0, 3, 2, 7, 1, 1, 1]


def mex(values):
    used = set(values)
    i = 0
    while i in used:
        i += 1
    return i


def literal(edges):
    """Literal subsets of neighbors, with a separate one-dot opening."""
    n = len(edges) + 1
    adj = [0] * n
    for a, b in edges:
        assert a != b and not (adj[a] >> b & 1)
        adj[a] |= 1 << b
        adj[b] |= 1 << a

    def ready(marked):
        mask = 0
        for i, row in enumerate(adj):
            if marked >> i & 1:
                mask |= row
        return mask & ~marked

    reach = 1
    while more := ready(reach):
        reach |= more
    assert reach == (1 << n) - 1

    @cache
    def score(marked):
        choices = ready(marked)
        subset, offered = choices, set()
        while subset:
            offered.add(score(marked | subset))
            subset = (subset - 1) & choices
        return mex(offered)

    labels = [score(1 << i) for i in range(n)]
    assert all(v < 1 << m.bit_count() for v, m in zip(labels, adj))
    return labels, max(m.bit_count() for m in adj)


def small():
    for k, edges in enumerate(SAMPLES):
        labels, degree = literal(edges)
        assert degree <= 3 and mex(labels) == k
        if k == 8:
            assert labels == LABELS
            assert [i for i, x in enumerate(labels) if x == 7] == [12]
            assert [i for i, x in enumerate(labels) if x == 6] == [5]
    for n in range(1, 27):
        assert mex(literal([(i, i+1) for i in range(n-1)])[0]) == n % 2
    print("All nine small trees and 26 paths passed. Unique starts for 6 and 7 are F and M.")


def independent(count):
    """Every ordered acyclic option set on count vertices, including terminals.

    A row is the vector of values of the local games played simultaneously
    with one fixed forest. Its previous rows are all that forest's options.
    Identical values are not used to identify games.
    """
    total = 0
    for children in product(*(tuple(tuple(j for j in range(i) if bits >> j & 1)
                                     for bits in range(1 << i)) for i in range(count))):
        def step(previous):
            out = []
            for i, sub in enumerate(children):
                options = {out[j] for j in sub}
                for row in previous:
                    options.add(row[i])
                    options.update(row[j] for j in sub)
                out.append(mex(options))
            return tuple(out)

        base = step([])
        # Two ordinary paths of both parities.
        def fork(height):
            a, b = 2 * height + 2, 4 * height + 3
            line = [base]
            for _ in range(b):
                line.append(step([line[-1]]))
            for _ in range(a):
                nxt = [step([line[0]])]
                for j in range(1, b+1):
                    nxt.append(step([line[j], line[j-1], nxt[-1]]))
                line = nxt
            return line[b]

        u = fork(count-1)
        first = step([u])
        for x, v, w in zip(base, u, first):
            assert (v == 1 if x == 0 else v >= 4)
            assert (w == (0, 2, 3)[x] if x < 3 else w >= 4)

        # A second fork with the first already present. Use its checked
        # first-fork law at the larger budget, clipping all entries at 4.
        # No number >=4 can change a mex below 4.
        pair = tuple((0, 2, 3)[x] if x < 3 else 4 for x in first)
        red = step([pair])
        blue = step([red])
        for v, x, y in zip(base, red, blue):
            assert (x == (1, 2)[v] if v < 2 else x >= 4)
            assert (y == (0, 3)[v] if v < 2 else y >= 4)
        # Check an arbitrary nonempty continuation, not just an ordinary path.
        tip = step([base, step([base])])
        for n in range(count+4):
            nxt = step([tip])
            for i in range(min(n, count)):
                assert {tip[i], nxt[i]} == {2*base[i], 2*base[i]+1}
            tip = nxt
        total += 1
    print(f"Checked all {total:,} descending move graphs with {count} states.")


def parameters():
    k = 1_000_000
    d = (k-1).bit_length()
    lo, hi = 3 << (d-2), (1 << d) - 1
    assert (d, lo, hi, hi-lo+1) == (20, 786432, 1048575, 262144)
    assert lo <= k <= hi and 2**19 < k < 2**20
    print(f"{d} neighbors, unique openings for {lo:,} through {hi:,} on one tree.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true", help="use 5 local states instead of 4")
    args = parser.parse_args()
    small()
    independent(5 if args.full else 4)
    parameters()
