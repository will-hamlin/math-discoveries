"""Construct a regular graph with an induced balanced union of cliques.

Example: python -B construct.py 19 6 4 > graph.json
Labels start at zero. 'parts' specifies the induced witness. A partition
into 'cliques' and at most one five-block 'cycle' certifies independence.
"""

import argparse
import json
from itertools import combinations

from factor import distribute, pair, totals


def obstruction(n, d, a):
    if not all(type(v) is int for v in (n, d, a)) or n < 2 or not 1 <= d < n:
        return "Expected n >= 2 and 1 <= d < n"
    if not 1 <= a <= min(n // 2, n - d):
        return "Use the normalized bound 1 <= a <= min(floor(n/2), n-d)"
    if n * d % 2:
        return "The degree sum must be even"
    if n > a * (d + 1):
        return "A maximal independent set would not cover all vertices"
    if a == 2 and n % 2 and 5 * (n - d - 1) > 2 * n:
        return "Odd-order triangle-free complement violates the odd-cycle bound"
    if a >= 3 and n == a * (d + 1) - 1 and d != 2:
        return "One vertex short of a union of cliques forces d=2"
    return None


def groups(sizes):
    start = 0
    out = []
    for size in sizes:
        out.append(list(range(start, start + size)))
        start += size
    return out


def split(n, s, a):
    """Opposite orders keep the individual rows and their sums balanced."""
    x = [(s + i) // a for i in range(a)]
    y = [(n - s + a - 1 - i) // a for i in range(a)]
    return x, y


def construct(n, d, a):
    reason = obstruction(n, d, a)
    if reason:
        raise ValueError(reason)
    s = min(n // 2, n - d)
    cliques, cycle = [], []
    if a == 1:
        cliques = [list(range(n))]
        parts = [[0]]
        edges = set(combinations(range(n), 2))
    elif a == 2:
        r = n - 1 - d
        if n % 2 == 0:
            h = n // 2
            cliques = groups([h, h])
            missing = {(i, h + (i + j) % h) for i in range(h) for j in range(r)}
            p = s // 2
            parts = [cliques[0][:p], cliques[1][p - 1 : s - 1]]
        else:
            k = r // 2
            u, eps = divmod(n - 5 * k, 2)
            cycle = groups([k, k + eps, k + u + eps, k + u, k - eps])
            counts = {
                (0, 1): k * (k + eps),
                (1, 2): k * (k + eps),
                (2, 3): k * (k + 2 * u + eps),
                (3, 4): k * (k - eps),
                (0, 4): k * (k - eps),
            }
            missing = set(distribute(cycle, counts))
            parts = [cycle[0][: s // 2], (cycle[1] + cycle[4])[: s - s // 2]]
        edges = set(combinations(range(n), 2)) - missing
    elif d == 2 and n == 3 * a - 1:
        # Use the complement of a pentagon on the first five vertices.
        cycle = groups([1] * 5)
        cliques = [list(range(i, i + 3)) for i in range(5, n, 3)]
        edges = {pair(i, (i + 2) % 5) for i in range(5)}
        edges.update(e for b in cliques for e in combinations(b, 2))
        parts = [[0], [1]] + [b[: 1 + (j < s - a)] for j, b in enumerate(cliques)]
    else:
        x, y = split(n, s, a)
        cells = groups(x + y)
        parts = cells[:a]
        cliques = [left + right for left, right in zip(parts, cells[a:])]
        edges = {e for b in cliques for e in combinations(b, 2)}
        edges.update(distribute(cells, totals(x, y, d)))
    return {
        "n": n,
        "d": d,
        "a": a,
        "edges": [list(e) for e in sorted(edges)],
        "parts": parts,
        "cliques": cliques,
        "cycle": cycle,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("n", "d", "a"):
        parser.add_argument(key, type=int)
    args = parser.parse_args()
    try:
        witness = construct(args.n, args.d, args.a)
    except ValueError as error:
        parser.error(str(error))
    print(json.dumps(witness, indent=2))
