"""Exact LinkStones strategy on the Cartesian product of a tree and a clique.

A position is a list of integers. Bit i of entry v says seat i in room v
is occupied. Tree vertices are numbered 0 through n-1. No search is used.
"""

from math import comb, prod


def tree(edges, n):
    """Construct a tree from a list of undirected edges, rejecting bad input."""
    if n < 1:
        raise ValueError("A tree needs at least one room")
    adj = [[] for _ in range(n)]
    total = 0
    for v, w in edges:
        if not (0 <= v < n and 0 <= w < n) or v == w:
            raise ValueError("Invalid edge")
        adj[v].append(w)
        adj[w].append(v)
        total += 1
    if total != n - 1:
        raise ValueError("A tree needs n-1 edges")
    traversal(adj, 0)
    return adj


def traversal(adj, root):
    parent = [-1] * len(adj)
    parent[root] = root
    order = [root]
    for v in order:
        for w in adj[v]:
            if parent[w] == -1:
                order.append(w)
                parent[w] = v
    if len(order) != len(adj):
        raise ValueError("Disconnected graph")
    return parent, order


def charge(m, score):
    """A zero branch puts no restriction on the parent."""
    return score - 1 if score else m


def down(adj, m, root):
    if m <= 0:
        raise ValueError("Capacity must be positive")
    parent, order = traversal(adj, root)
    score = [m] * len(adj)
    for v in reversed(order[1:]):
        w = parent[v]
        score[w] = min(score[w], charge(m, score[v]))
    return parent, order, score


def opening_scores(adj, m):
    """Reroot at every vertex in linear time. A 1 means every seat wins."""
    parent, order, score = down(adj, m, 0)
    incoming = [m] * len(adj)
    targets = [m] * len(adj)
    for v in order:
        first, second = incoming[v], m
        for w in adj[v]:
            if w == parent[v]:
                continue
            cost = charge(m, score[w])
            if cost < first:
                first, second = cost, first
            elif cost < second:
                second = cost
        targets[v] = first
        for w in adj[v]:
            if w != parent[v]:
                other = second if charge(m, score[w]) == first else first
                incoming[w] = charge(m, other)
    return targets


def counts(adj, m, state):
    """Unique final room counts of any winning turn, or the input counts if lost."""
    if len(state) != len(adj) or not any(state):
        raise ValueError("A position after the opening is required")
    if any(mask < 0 or mask.bit_length() > m for mask in state):
        raise ValueError("Bad seat mask")
    root = next(v for v, mask in enumerate(state) if mask)
    parent, order, score = down(adj, m, root)
    k = [mask.bit_count() for mask in state]
    goal = [m if used else 0 for used in k]
    for w in order[1:]:
        v = parent[w]
        if k[w]:
            if not k[v]:
                raise ValueError("Occupied rooms must be connected")
        elif 0 < score[w] <= k[v]:
            goal[w] = score[w]
        elif k[v]:
            goal[v] = min(goal[v], charge(m, score[w]))
    return goal


def options(adj, m, state):
    """Return one winning successor and the exact number of winning turns.

    The result (None, 0) denotes a losing position. Each turn is a set,
    so different orders of writing down the same stones count only once.
    """
    goal = counts(adj, m, state)
    if all(x.bit_count() == y for x, y in zip(state, goal)):
        return None, 0
    result = list(state)
    ways = []
    for v, k in enumerate(goal):
        d = k - state[v].bit_count()
        if not d:
            continue
        if state[v]:
            avail = ((1 << m) - 1) ^ state[v]
        else:
            avail = next(state[w] for w in adj[v] if state[w])
        ways.append(comb(avail.bit_count(), d))
        for _ in range(d):
            result[v] |= avail & -avail
            avail &= avail - 1
    return result, prod(ways)


def corridor(n, m):
    """Winning room numbers, counted from 1, on the path of n rooms."""
    if n < 1 or m < 1:
        raise ValueError("Width and capacity must be positive")
    if n % (m + 1) == m - 1:
        return []
    return sorted(set(range(m, n + 1, m + 1)) | set(range(n + 1 - m, 0, -m - 1)))
