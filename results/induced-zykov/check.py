"""Validate a witness without importing the construction or flow code.

Run 'python -B check.py graph.json' or pipe the constructor's output to stdin.
"""

import json
import sys
from itertools import combinations
from pathlib import Path


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def flatten(parts, n):
    require(
        type(parts) is list and all(type(b) is list and b for b in parts),
        "Expected a list of nonempty blocks",
    )
    flat = [v for b in parts for v in b]
    require(
        all(type(v) is int and 0 <= v < n for v in flat)
        and len(set(flat)) == len(flat),
        "Bad or repeated vertex",
    )
    return flat


def check(data):
    n, d, a = (data[k] for k in ("n", "d", "a"))
    require(
        all(type(v) is int for v in (n, d, a))
        and 1 <= d < n
        and 1 <= a <= min(n // 2, n - d),
        "Bad parameter triple",
    )
    adjacency = [set() for _ in range(n)]
    for u, v in data["edges"]:
        require(
            type(u) is int
            and type(v) is int
            and 0 <= u < v < n
            and v not in adjacency[u],
            "Bad or repeated edge",
        )
        adjacency[u].add(v)
        adjacency[v].add(u)
    require(all(len(row) == d for row in adjacency), "Graph is not regular")

    parts = data["parts"]
    induced = flatten(parts, n)
    require(
        len(parts) == a and len(induced) == min(n // 2, n - d), "Wrong witness sizes"
    )
    require(
        max(map(len, parts)) - min(map(len, parts)) <= 1, "Unbalanced induced cliques"
    )
    chosen = set(induced)
    for block in parts:
        for v in block:
            require(adjacency[v] & chosen == set(block) - {v}, "Wrong induced graph")

    cliques = data["cliques"]
    cycle = data["cycle"]
    require(
        type(cycle) is list and len(cycle) in (0, 5),
        "Expected zero or five cyclic blocks",
    )
    require(
        type(cliques) is list and len(cliques) + (2 if cycle else 0) == a,
        "Invalid independence budget",
    )
    require(len(flatten(cliques + cycle, n)) == n, "Incomplete partition")
    for block in cliques + cycle:
        require(
            all(v in adjacency[u] for u, v in combinations(block, 2)),
            "Non-clique in the independence certificate",
        )
    # An independent set meets each clique at most once. Among the five
    # cyclic blocks it can meet at most two, since indices of any two
    # blocks it meets must be consecutive on the pentagon.
    for i, j in combinations(range(len(cycle)), 2):
        if j - i not in (1, 4):
            require(
                all(v in adjacency[u] for u in cycle[i] for v in cycle[j]),
                "Missing cross edge in the pentagon certificate",
            )
    return adjacency


if __name__ == "__main__":
    data = (
        json.loads(Path(sys.argv[1]).read_text(encoding="utf-8-sig"))
        if len(sys.argv) > 1
        else json.load(sys.stdin)
    )
    check(data)
    print(
        f"Verified n={data['n']}, d={data['d']}, independence number {data['a']} and the induced witness."
    )
