"""Check the construction, the certificates, and small-instance feasibility."""

import argparse
import json
from collections import Counter
from itertools import combinations
from pathlib import Path

from check import check, require
from construct import construct, obstruction
from cuts import audit
from factor import _round

HERE = Path(__file__).resolve().parent


def regular_graphs(n, d):
    """Generate labeled graphs by deciding all later neighbors of vertex i."""
    rows = [0] * n

    def visit(i):
        if i == n:
            yield tuple(rows)
            return
        need = d - rows[i].bit_count()
        possible = [j for j in range(i + 1, n) if rows[j].bit_count() < d]
        if need < 0 or need > len(possible):
            return
        for group in combinations(possible, need):
            for j in group:
                rows[i] |= 1 << j
                rows[j] |= 1 << i
            if all(d - rows[j].bit_count() <= n - i - 2 for j in range(i + 1, n)):
                yield from visit(i + 1)
            for j in group:
                rows[i] ^= 1 << j
                rows[j] ^= 1 << i

    return visit(0)


def independence(rows, active):
    """Branch independently of the proof on including the least vertex."""
    if not active:
        return 0
    v = active & -active
    rest = active ^ v
    return max(
        independence(rows, rest),
        1 + independence(rows, rest & ~rows[v.bit_length() - 1]),
    )


def exhaustive():
    total = 0
    for n in range(2, 9):
        for d in range(1, n):
            # Do not use parity or the feasibility formula to prune the enumeration.
            smallest = n
            for rows in regular_graphs(n, d):
                total += 1
                smallest = min(smallest, independence(rows, (1 << n) - 1))
            for a in range(1, min(n // 2, n - d) + 1):
                require(
                    (obstruction(n, d, a) is None) == (smallest <= a),
                    f"Disagrees with exhaustive feasibility at {(n, d, a)}",
                )
    return total


def test_rounding():
    # Two disjoint half-triangles. Exercise both signs of the joining change.
    cycles = [(6, 7), (7, 8), (6, 8), (9, 10), (10, 11), (9, 11)]
    cap = {edge: 1 for edge in combinations(range(6, 12), 2)}
    for saturated in (0, 1):
        twice = {e: 1 if e in cycles else 2 * saturated for e in cap}
        actual = _round(6, twice, cap)
        for v in range(6, 12):
            require(
                sum(w for e, w in twice.items() if v in e)
                == 2 * sum(w for e, w in actual.items() if v in e),
                "Changed a demand",
            )
        require(
            all(type(w) is int and 0 <= w <= cap[e] for e, w in actual.items()),
            "Capacity or integrality failure",
        )


def test_examples():
    for path in sorted((HERE / "examples").glob("*.json")):
        saved = json.loads(path.read_text(encoding="utf-8"))
        check(saved)
        require(
            saved == construct(saved["n"], saved["d"], saved["a"]),
            f"Changed example {path.name}",
        )
    # The checker must reject an invalid graph and a false witness independently.
    data = construct(13, 8, 3)
    data["edges"].pop()
    expect_failure(data)
    data = construct(13, 8, 3)
    data["parts"][0][0] = data["parts"][1][0]
    expect_failure(data)
    data = construct(11, 6, 2)
    data["cycle"][1], data["cycle"][2] = data["cycle"][2], data["cycle"][1]
    expect_failure(data)


def expect_failure(data):
    try:
        check(data)
    except ValueError:
        return
    raise ValueError("Damaged certificate accepted")


def sweep(limit):
    counts = Counter()
    for n in range(2, limit + 1):
        for d in range(1, n):
            for a in range(1, min(n // 2, n - d) + 1):
                why = obstruction(n, d, a)
                if why is not None:
                    counts["excluded"] += 1
                    continue
                data = construct(n, d, a)
                require(
                    (data["n"], data["d"], data["a"]) == (n, d, a), "Changed parameters"
                )
                rows = check(data)
                if n <= 13:
                    masks = [sum(1 << v for v in row) for row in rows]
                    require(
                        independence(masks, (1 << n) - 1) == a, "Independence mismatch"
                    )
                counts["constructed"] += 1
    return counts


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--through", default=24, type=int)
    args = parser.parse_args()
    if args.through < 2:
        parser.error("The maximum order must be at least two")
    test_rounding()
    test_examples()
    print(
        f"Exhausted {exhaustive()} positive-degree regular graphs on 2 through 8 vertices."
    )
    print(f"Checked {audit()} endpoint cuts.")
    summary = sweep(args.through)
    print(
        f"Through order {args.through}, checked {summary['constructed']} graphs and "
        f"classified {summary['excluded']} triples as infeasible by the criteria."
    )
