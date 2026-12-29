"""A second calculation by removing roots from unlabeled forests."""
from collections import Counter
from functools import cache
from itertools import product


@cache
def score(forest):
    """Each root is available. Selected roots are replaced by all their children."""
    groups = Counter(forest)
    used = set()
    for picks in product(*(range(v+1) for v in groups.values())):
        if not any(picks):
            continue
        remaining = []
        for (tree, n), r in zip(groups.items(), picks):
            remaining.extend([tree]*(n-r))
            remaining.extend(tree*r)
        used.add(score(tuple(sorted(remaining))))
    value = 0
    while value in used:
        value += 1
    return value


def ratings(d, arms):
    """Build the actual tree and try one vertex of each symmetry type as root."""
    edges = [[]]
    representatives = {"hub": 0}

    def child(p):
        index = len(edges)
        edges.append([p])
        edges[p].append(index)
        return index

    for _ in range(d):
        representatives["direct"] = child(0)
    for a in arms:
        u = child(0)
        representatives[f"branch {a}"] = u
        for _ in range(a):
            representatives[f"tip {a}"] = child(u)

    def below(i, parent):
        return tuple(sorted(below(j, i) for j in edges[i] if j != parent))

    return {name: score(below(v, None)) for name, v in representatives.items()}


def grow(limit):
    """Begin with one root. Attach a leaf to it or to a neighbor at each step."""
    profiles = {()}
    for n in range(1, limit+1):
        for sizes in sorted(profiles):
            d = sizes.count(0)
            yield n, d, sizes[d:]
        after = set()
        for sizes in profiles:
            after.add((0,) + sizes)
            for i, s in enumerate(sizes):
                if i and sizes[i-1] == s:
                    continue
                after.add(tuple(sorted(sizes[:i]+(s+1,)+sizes[i+1:])))
        profiles = after
