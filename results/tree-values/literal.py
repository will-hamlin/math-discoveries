"""Small LinkStones boards with distinct vertices, only Python's standard library."""
from collections import Counter
from functools import cache
from itertools import permutations, product


def mex(s):
    x = 0
    while x in s:
        x += 1
    return x


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask ^= bit


def subsets(mask):
    x = mask
    while x:
        yield x
        x = (x-1) & mask


def graph(n, edges):
    a = [0]*n
    for u, v in edges:
        if u == v or not (0 <= u < n and 0 <= v < n):
            raise ValueError("Use different vertices in range")
        if a[u] >> v & 1:
            raise ValueError("Edges must be distinct")
        a[u] |= 1 << v
        a[v] |= 1 << u
    return tuple(a)


def board(direct, arms):
    edges, names = [], ["hub"]
    for _ in range(direct):
        edges.append((0, len(names)))
        names.append("direct")
    for k in arms:
        v = len(names)
        edges.append((0, v))
        names.append(f"branch {k}")
        for _ in range(k):
            edges.append((v, len(names)))
            names.append(f"tip {k}")
    return graph(len(names), edges), names


def transitions(g, p):
    if not p:
        return tuple(1 << i for i in range(len(g)))
    f = 0
    for v in bits(p):
        f |= g[v.bit_length()-1]
    return tuple(p | x for x in subsets(f & ~p))


def solve(g, stats=None):
    """Literal mex at every reachable position, including the opening."""
    full = (1 << len(g))-1

    @cache
    def adjacent(p):
        if p == 0:
            return 0
        return adjacent(p & (p-1)) | g[(p & -p).bit_length()-1]

    @cache
    def measure(p):
        a = adjacent(p) & ~p
        x = mex({measure(p | take) for take in subsets(a)})
        if stats is not None:
            vacant = full ^ p
            h = vacant & ~a
            f = a & ~adjacent(h)
            assert f.bit_count() <= x <= vacant.bit_count()
            outside = a ^ f
            assert (x == f.bit_count()) == all(
                measure(p | take) > f.bit_count()
                for take in subsets(a) if take & outside)
            stats["positions"] += 1
            stats["moves"] += (1 << a.bit_count())-1
            if h and not h & ~adjacent(a):
                if f.bit_count() >= h.bit_count():
                    assert x == vacant.bit_count()
                    stats["saturated"] += 1
                    if f.bit_count() == h.bit_count():
                        stats["equal"] += 1
                elif x == vacant.bit_count():
                    stats["converse_fails"] += 1
        return x

    values = tuple(measure(1 << i) for i in range(len(g)))
    result = mex(set(values)), values
    measure.cache_clear()
    adjacent.cache_clear()
    return result


def combined(g, h):
    """Play the two boards together, using only literal legal moves and losses."""
    @cache
    def first(p):
        return transitions(g, p)

    @cache
    def second(p):
        return transitions(h, p)

    @cache
    def lost(x, y):
        return (not any(lost(u, y) for u in first(x)) and
                not any(lost(x, v) for v in second(y)))

    a = [u.bit_length()-1 for u in first(0) if lost(u, 0)]
    b = [u.bit_length()-1 for u in second(0) if lost(0, u)]
    n = lost.cache_info().currsize
    first.cache_clear()
    second.cache_clear()
    lost.cache_clear()
    return a, b, n


def canonical(g):
    """Sort by degree and the multiset of neighbor degrees. Try every remaining tie."""
    groups = {}
    for i, nb in enumerate(g):
        sig = nb.bit_count(), tuple(sorted(g[b.bit_length()-1].bit_count() for b in bits(nb)))
        groups.setdefault(sig, []).append(i)
    best = None
    for rows in product(*(permutations(groups[key]) for key in sorted(groups))):
        order = [i for row in rows for i in row]
        current = tuple(sum(((g[i] >> j) & 1) << k for k, j in enumerate(order)) for i in order)
        if best is None or current < best:
            best = current
    return best


def connected(limit):
    """Every connected graph has a vertex whose removal preserves connectivity."""
    level = {(0,)}
    for n in range(1, limit+1):
        yield n, level
        if n == limit:
            break
        following = set()
        for g in level:
            for mask in range(1, 1 << n):
                new = tuple(nb | (((mask >> i) & 1) << n) for i, nb in enumerate(g))
                following.add(canonical(new + (mask,)))
        level = following


def sweep(n):
    stats = Counter()
    for size, graphs in connected(n):
        counts = Counter(solve(g, stats)[0] for g in graphs)
        stats["graphs"] += len(graphs)
        yield size, counts, stats
