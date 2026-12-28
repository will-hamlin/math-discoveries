"""Integer edge counts for the two-row construction. No solver or graph library."""

from collections import deque
from itertools import combinations


def pair(i, j):
    return (i, j) if i < j else (j, i)


def _transport(b, cap):
    """Integral flow in the bipartite double cover, returned as oriented loads."""
    m = len(b)
    source, sink = 2 * m, 2 * m + 1
    adj = [{} for _ in range(sink + 1)]

    def arc(u, v, w):
        adj[u][v] = w
        adj[v][u] = 0

    for i, demand in enumerate(b):
        arc(source, i, demand)
        arc(i + m, sink, demand)
    for (i, j), c in cap.items():
        arc(i, j + m, c)
        arc(j, i + m, c)

    def push(u, want, children):
        if u == sink:
            return want
        sent = 0
        while children[u] and sent < want:
            v = children[u][-1]
            sent_now = push(v, min(want - sent, adj[u][v]), children)
            adj[u][v] -= sent_now
            adj[v][u] += sent_now
            sent += sent_now
            if not sent_now or not adj[u][v]:
                children[u].pop()
        return sent

    # Integral blocking flows. Paths are short for the two-row host.
    while any(adj[source].values()):
        level = [-1] * len(adj)
        level[source] = 0
        queue = deque([source])
        while queue:
            u = queue.popleft()
            for v, residual in adj[u].items():
                if residual and level[v] < 0:
                    level[v] = level[u] + 1
                    queue.append(v)
        if level[sink] < 0:
            raise ValueError("Unmet cut in the double cover")
        children = [
            [v for v in row if level[v] == level[u] + 1] for u, row in enumerate(adj)
        ]

        if not push(source, sum(b), children):
            raise ValueError("No progress in the double cover")

    return {(i, j): adj[j + m][i] + adj[i + m][j] for i, j in cap}


def _round(first_y, twice, cap):
    """Round half-units along Euler circuits. Odd circuits pair across the Y row."""
    result = {key: w // 2 for key, w in twice.items()}
    odd = [set() for _ in range(2 * first_y)]
    for (i, j), w in twice.items():
        if w % 2:
            odd[i].add(j)
            odd[j].add(i)
    if any(len(row) % 2 for row in odd):
        raise ValueError("Nonintegral vertex demand")

    def round_walk(walk, parity):
        for idx in range(parity, len(walk) - 1, 2):
            result[pair(walk[idx], walk[idx + 1])] += 1

    pending = None
    for start in range(first_y, 2 * first_y):
        if not odd[start]:
            continue
        stack, tour = [start], []
        while stack:
            u = stack[-1]
            if odd[u]:
                v = min(odd[u])
                odd[u].remove(v)
                odd[v].remove(u)
                stack.append(v)
            else:
                tour.append(stack.pop())
        if tour[0] != tour[-1]:
            raise ValueError("Open Euler walk")
        if (len(tour) - 1) % 2 == 0:
            round_walk(tour, 0)
        elif pending is None:
            pending = tour
        else:
            joining = pair(start, pending[0])
            # Consecutive components have an integral connecting edge.
            delta = 1 if result[joining] < cap[joining] else -1
            result[joining] += delta
            for walk in (pending, tour):
                round_walk(walk, 1 if delta == 1 else 0)
            pending = None
    if pending is not None or any(odd):
        raise ValueError("Unpaired odd component")
    return result


def totals(x, y, d):
    """Complete cliques X_i + Y_i to degree d without adding any X-X edge."""
    a = len(x)
    sizes = x + y
    residual = [d + 1 - xi - yi for xi, yi in zip(x, y)]
    target = [size * residual[i % a] for i, size in enumerate(sizes)]
    if min(target) < 0 or sum(target) % 2:
        raise ValueError("Invalid residual degrees")
    cap = {
        (i, j): sizes[i] * sizes[j]
        for i, j in combinations(range(2 * a), 2)
        if j >= a and i % a != j % a
    }
    counts = _round(a, _transport(target, cap), cap)
    got = [0] * len(target)
    for (i, j), w in counts.items():
        if not 0 <= w <= cap[i, j]:
            raise ValueError("Capacity error")
        got[i] += w
        got[j] += w
    if got != target:
        raise ValueError("Demand error after rounding")
    return counts


def distribute(groups, counts):
    """Spread integer cell-pair counts evenly, with no duplicate edge.

    In each pair the first side gets row lengths differing by at most one.
    Run the second side cyclically through those rows. Within each group we
    keep a pointer so all extra incidences balance across successive pairs.
    """
    pos = [0] * len(groups)
    for (i, j), w in sorted(counts.items()):
        left, right = groups[i], groups[j]
        if not 0 <= w <= len(left) * len(right):
            raise ValueError("Infeasible cell count")
        whole, extra = divmod(w, len(left))
        for k in range(min(w, len(left))):
            u = left[(pos[i] + k) % len(left)]
            for _ in range(whole + (k < extra)):
                v = right[pos[j]]
                pos[j] = (pos[j] + 1) % len(right)
                yield pair(u, v)
        pos[i] = (pos[i] + extra) % len(left)
    if any(pos):
        raise ValueError("Nonuniform final cell degrees")
