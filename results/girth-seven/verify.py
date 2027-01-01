"""Direct deletion tests on small graphs for the girth-seven theorem."""

from collections import Counter, deque
from functools import cache
from itertools import product


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def graph(n, edges):
    adj = [0] * n
    for i, j in edges:
        assert i != j
        adj[i] |= 1 << j
        adj[j] |= 1 << i
    return adj


def girth(adj):
    best = float("inf")
    for start in range(len(adj)):
        queue = deque([start])
        dist, parent = {start: 0}, {start: None}
        while queue:
            i = queue.popleft()
            for j in bits(adj[i]):
                if j not in dist:
                    parent[j] = i
                    dist[j] = dist[i] + 1
                    queue.append(j)
                elif j != parent[i]:
                    best = min(best, dist[i] + dist[j] + 1)
        assert len(dist) == len(adj)
    return best


def examine(adj):
    """Visit independent sets once. Stop taking supersets after isolation."""
    n = len(adj)
    all_nodes = (1 << n) - 1
    closed = [ns | (1 << i) for i, ns in enumerate(adj)]
    counts, examples = Counter(), {}
    best = -1
    efficient = True

    def isolate(dark):
        return not any(adj[i] & dark for i in bits(dark))

    def minimal(centers):
        for skipped in bits(centers):
            dark = all_nodes
            for i in bits(centers ^ (1 << skipped)):
                dark &= ~closed[i]
            if isolate(dark):
                return False
        return True

    def visit(centers, dark, left):
        nonlocal best, efficient
        if isolate(dark):
            if minimal(centers):
                size = centers.bit_count()
                counts[size] += 1
                examples.setdefault(size, list(bits(centers)))
                score = n - dark.bit_count()
                if score > best:
                    best = score
                    efficient = True
                if score == best:
                    efficient &= not dark and sum(
                        closed[i].bit_count() for i in bits(centers)
                    ) == n
            return
        while left:
            bit = left & -left
            left ^= bit
            mask = ~closed[bit.bit_length() - 1]
            visit(centers | bit, dark & mask, left & mask)

    visit(0, all_nodes, all_nodes)
    assert counts
    return dict(sorted(counts.items())), efficient, examples


@cache
def rooted(n):
    """Unlabelled rooted trees as sorted tuples of child trees."""
    if n == 1:
        return ((),)
    trees = []

    def fill(left, lo, children):
        if left == 0:
            trees.append(children)
        for size in range(lo, left + 1):
            for t in rooted(size):
                if size > lo or not children or t >= children[-1]:
                    fill(left - size, size, children + (t,))

    fill(n - 1, 1, ())
    return tuple(trees)


def extra_sizes(n, k):
    if k == 1:
        yield (n,)
    else:
        for m in range(n + 1):
            for tail in extra_sizes(n - m, k - 1):
                yield (m,) + tail


def unicyclic(n):
    """A cycle decorated by a bracelet of rooted trees."""
    for k in range(7, n + 1):
        for sizes in extra_sizes(n - k, k):
            for row in product(*(rooted(m + 1) for m in sizes)):
                if any(row > r[i:] + r[:i] for r in (row, row[::-1]) for i in range(k)):
                    continue
                edges = [(i, (i + 1) % k) for i in range(k)]

                def grow(p, branches):
                    for tree in branches:
                        child = len(edges)
                        edges.append((p, child))
                        grow(child, tree)

                for i, tree in enumerate(row):
                    grow(i, tree)
                assert len(edges) == n
                yield graph(n, edges)


def cubic_examples():
    # Coordinates as in Bernardo Quintero's verify_examples.py, see STATUS.md.
    edges = [(i, (i + 1) % 24) for i in range(24)]
    edges += [(i, (i + (12, 7, -7)[i % 3]) % 24) for i in range(24)]
    yield "McGee", graph(24, edges)
    edges = []
    for i in range(7):
        for s in (1, 2, 3):
            a = 4 * i + s
            edges += [(a, 4 * i), (a, 4 * ((i + s) % 7) + s)]
    yield "Coxeter", graph(28, edges)


def main():
    checked = well = exceptions = 0
    for n in range(7, 14):
        for adj in unicyclic(n):
            assert girth(adj) >= 7
            checked += 1
            counts, efficient, _ = examine(adj)
            if len(counts) == 1:
                well += 1
                assert n in (7, 9) and all(ns.bit_count() == 2 for ns in adj)
                if not efficient:
                    assert n == 7 and counts == {2: 7}
                    exceptions += 1
    print(checked, "unicyclic graphs,", well, "well-ve-covered,", exceptions, "exception")
    assert (checked, well, exceptions) == (1247, 2, 1)
    for name, adj in cubic_examples():
        assert all(x.bit_count() == 3 for x in adj) and girth(adj) == 7
        counts, _, examples = examine(adj)
        print(name, counts, "witnesses", examples)
        assert counts == {
            "McGee": {5: 32, 6: 528, 7: 304, 8: 26},
            "Coxeter": {6: 84, 7: 1912, 8: 924, 9: 56, 10: 84},
        }[name]


if __name__ == "__main__":
    main()
