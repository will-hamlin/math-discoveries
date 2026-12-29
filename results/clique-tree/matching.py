"""A static certificate for second-player wins. No game tree or seat masks."""

from rooms import opening_scores


def certificate(adj, m):
    """Return the unique matching, or None if the first player wins."""
    scores = opening_scores(adj, m)
    if 1 in scores:
        return None
    # The zero-score rooms are forced. Peel leaves of their induced forest.
    alive = [x == 0 for x in scores]
    degree = [sum(alive[w] for w in row) for row in adj]
    leaves = [v for v in range(len(adj)) if alive[v] and degree[v] == 1]
    result = []
    while leaves:
        x = leaves.pop()
        if not alive[x]:
            continue
        y = next(w for w in adj[x] if alive[w])
        result.append((x, y))
        alive[x] = alive[y] = False
        for v in (x, y):
            for w in adj[v]:
                if alive[w]:
                    degree[w] -= 1
                    if degree[w] == 1:
                        leaves.append(w)
    if any(alive):
        raise ArithmeticError("Unpaired room")
    return result


def check(adj, m, pairs):
    """Verify the pairing and path conditions directly, in linear time."""
    if m < 1:
        return False
    n = len(adj)
    matched = [False] * n
    for x, y in pairs:
        if not (0 <= x < n and 0 <= y < n) or matched[x] or matched[y]:
            return False
        if y not in adj[x]:
            return False
        matched[x] = matched[y] = True

    # Longest paths starting in an unmatched component are read from
    # distances to its two diameter endpoints, with distance in vertices.
    def distances(start):
        dist = {start: 1}
        queue = [start]
        for v in queue:
            for w in adj[v]:
                if not matched[w] and w not in dist:
                    queue.append(w)
                    dist[w] = dist[v] + 1
        return queue[-1], dist

    longest = [0] * n
    for x in range(n):
        if matched[x] or longest[x]:
            continue
        a, _ = distances(x)
        b, first = distances(a)
        if first[b] >= m:
            return False
        _, other = distances(b)
        for v in first:
            longest[v] = max(first[v], other[v])
    return m == 1 or all(
        any(longest[w] == m - 1 for w in adj[v])
        for v in range(n) if matched[v]
    )
