"""Labeled graph census by degree sequence, with exact multiplicities."""

from collections import Counter, defaultdict
from itertools import combinations
from math import comb, factorial

pop = int.bit_count


def require(condition, err):
    if not condition:
        raise ValueError(err)


def graph(n, edges):
    g = [0] * n
    for a, b in edges:
        require(
            0 <= a < b < n and not (g[a] >> b & 1), "loop, repeated or invalid edge"
        )
        g[a] |= 1 << b
        g[b] |= 1 << a
    return tuple(g)


def edge_list(g):
    return [[a, b] for a, b in combinations(range(len(g)), 2) if g[a] >> b & 1]


def profile(g):
    """Flood-fill the induced graph separately for each nonempty set."""
    n = len(g)
    out = [0] * (n + 1)
    for s in range(1, 1 << n):
        pending = s & -s
        reached = pending
        while pending:
            pivot = pending & -pending
            pending ^= pivot
            new = g[pivot.bit_length() - 1] & s & ~reached
            reached |= new
            pending |= new
        if reached == s:
            out[pop(s)] += 1
    return tuple(out)


def kappa(f):
    n = len(f) - 1
    return min((n - k for k in range(2, n + 1) if f[k] < comb(n, k)), default=n - 1)


def degree_lists(n, total, minimum=1):
    """All nondecreasing degree lists of connected candidates, with repetition."""

    def visit(a, r, lo, seq):
        if not a:
            if r == 0:
                yield seq
            return
        for d in range(max(lo, r - (a - 1) * (n - 1)), min(n - 1, r // a) + 1):
            yield from visit(a - 1, r - d, d, seq + (d,))

    yield from visit(n, total, minimum, ())


def completions(degrees):
    """All completions modulo permutations fixing the processed vertices.

    At a branching step, unprocessed vertices with equal prescribed degree
    and the same neighbors in the processed part are interchangeable. For
    each such cell only the number chosen as new neighbors matters. The
    returned multiplicities count all labeled choices, not their orbits.
    """
    n = len(degrees)
    need = list(degrees)
    g = [0] * n

    def visit(active, mult):
        if not active:
            yield tuple(g), mult
            return
        m = len(active) - 1
        if any(need[v] > m for v in active):
            return
        i = min(active, key=lambda v: (min(need[v], m - need[v]), -need[v], v))
        left = [v for v in active if v != i]
        cells = defaultdict(list)
        for v in left:
            cells[need[v], g[v]].append(v)
        groups = list(cells.values())

        def choose(j, want, room, picked, weight):
            if want == 0:
                for v in picked:
                    need[v] -= 1
                    g[v] |= 1 << i
                    g[i] |= 1 << v
                yield from visit([v for v in left if need[v]], weight)
                for v in picked:
                    g[i] ^= 1 << v
                    g[v] ^= 1 << i
                    need[v] += 1
                return
            cell = groups[j]
            rem = room - len(cell)
            for k in range(max(0, want - rem), min(want, len(cell)) + 1):
                yield from choose(
                    j + 1, want - k, rem, picked + cell[:k], weight * comb(len(cell), k)
                )

        yield from choose(0, need[i], m, [], mult)

    yield from visit([i for i, d in enumerate(need) if d], 1)


def census(n, m, minimum=1):
    """Return all componentwise maximal profiles with attained labeled counts."""
    counts = Counter()
    examples = {}
    leaves = total = 0
    for degrees in degree_lists(n, 2 * m, minimum):
        ways = factorial(n)
        for r in Counter(degrees).values():
            ways //= factorial(r)
        for g, weight in completions(degrees):
            leaves += 1
            require(tuple(map(pop, g)) == degrees, "degree mismatch")
            f = profile(g)
            total += weight * ways
            if f[-1]:
                counts[f] += weight * ways
                examples[f] = g
    if not minimum:
        require(total == comb(comb(n, 2), m), "missing or overcounted labeled graph")
    maximal = []
    for f in sorted(counts, reverse=True):
        if not any(all(a <= b for a, b in zip(f, h)) for h in maximal):
            maximal.append(f)
    best = max(map(sum, maximal))
    return {
        "n": n,
        "m": m,
        "leaves": leaves,
        "total": total,
        "connected": sum(counts.values()),
        "distinct_profiles": len(counts),
        "best": best,
        "at_half": sum(weight for f, weight in counts.items() if sum(f) == best),
        "by_size": list(map(max, zip(*counts))),
        "maximal": [
            {"profile": list(f), "graphs": counts[f], "example": edge_list(examples[f])}
            for f in maximal
        ],
    }


def example(a=3, b=4):
    """Left vertices 0..a-1, right a..a+b-1. Missing (0,a) and (1,a+1)."""
    n = a + b
    edges = [
        (u, v)
        for u in range(a)
        for v in range(a, n)
        if (u, v) not in [(0, a), (1, a + 1)]
    ]
    g = graph(n, edges)
    require(min(map(pop, g)) == a - 1 and profile(g)[-1] == 1, "invalid base graph")
    rows = []
    for e in combinations(range(n), 2):
        if e in edges:
            continue
        h = graph(n, edges + [e])
        f = profile(h)
        rows.append(
            {
                "insert": list(e),
                "profile": list(f),
                "connected_sets": sum(f),
                "kappa": kappa(f),
            }
        )
    return {"base": edges, "base_profile": list(profile(g)), "insertions": rows}
