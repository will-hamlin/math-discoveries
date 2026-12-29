"""Enumerate every matching and every oriented simple path on small trees."""

from matching import certificate, check
from rooms import opening_scores
from shapes import shapes


def matchings(edges, taken=0, prefix=()):
    yield taken, frozenset(prefix)
    for i, (u, v) in enumerate(edges):
        mask = (1 << u) | (1 << v)
        if not mask & taken:
            yield from matchings(edges[i + 1 :], taken | mask, (*prefix, (u, v)))


def paths(adj):
    # Each pair gives a first vertex and the bit mask of the rest of the path.
    n = len(adj)
    rows = [[] for _ in range(n + 2)]
    for root in range(n):
        queue = [(root, -1, 0)]
        for u, parent, rest in queue:
            rows[rest.bit_count() + 1].append((1 << root, rest))
            for v in adj[u]:
                if v != parent:
                    queue.append((v, u, rest | (1 << v)))
    return rows


def valid(rows, taken):
    witnesses = 0
    for first, rest in rows:
        if not (rest & taken):
            if not (first & taken):
                return False
            witnesses |= first
    return witnesses == taken


def examine(limit):
    if not __debug__:
        raise SystemExit("Use Python without -O")
    solved = checked = positive = 0
    for n in range(1, limit + 1):
        for adj in shapes(n):
            edges = [(u, v) for u in range(n) for v in adj[u] if u < v]
            all_pairs = list(matchings(edges))
            for m, rows in enumerate(paths(adj)[1:], 1):
                solved += 1
                checked += len(all_pairs)
                winners = [p for mask, p in all_pairs if valid(rows, mask)]
                assert len(winners) == int(1 not in opening_scores(adj, m)), (adj, m, winners)
                pairs = certificate(adj, m)
                if not winners:
                    assert pairs is None
                    continue
                positive += 1
                assert check(adj, m, pairs)
                assert frozenset(tuple(sorted(p)) for p in pairs) == winners[0]
                if n <= 8:
                    for mask, p in all_pairs:
                        assert check(adj, m, p) == valid(rows, mask)
    print(f"{solved:,} tree and capacity combinations, {checked:,} matching tests. "
          f"{positive:,} second-player wins, each with exactly one matching.")


if __name__ == "__main__":
    examine(11)
