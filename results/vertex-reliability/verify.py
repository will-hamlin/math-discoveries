"""Reproduce the seven-vertex example and exhaustive minimality test.

Pure Python 3.10+, no network, no graph library.  'python -B verify.py'
checks the supplied certificate.  Append --save to write a fresh one.
"""

import argparse
import json
from collections import Counter
from itertools import combinations, permutations
from math import factorial, prod
from pathlib import Path

from census import (
    census,
    completions,
    degree_lists,
    example,
    graph,
    kappa,
    pop,
    profile,
    require,
)

HERE = Path(__file__).resolve().parent
LABELS = "ABC1234"
X = (0, 7, 10, 20, 25, 19, 7, 1)
Y = (0, 7, 11, 25, 30, 20, 7, 1)
W = (0, 7, 11, 22, 30, 21, 7, 1)


def add(g, i, j):
    h = list(g)
    require(i < j and not (h[i] >> j & 1), "insertion is not a nonedge")
    h[i] |= 1 << j
    h[j] |= 1 << i
    return tuple(h)


def graph_sets(g):
    """Independent of profile(): grow connected subsets one vertex at a time."""
    reach = {1 << i for i in range(len(g))}
    for _ in range(len(g) - 1):
        new = set()
        for mask in reach:
            for i, adj in enumerate(g):
                if adj & mask:
                    new.add(mask | (1 << i))
        reach.update(new)
    counts = Counter(map(pop, reach))
    require(
        tuple(counts[k] for k in range(len(g) + 1)) == profile(g), "traversal mismatch"
    )
    return reach


def named(sets):
    return [
        "".join(c for i, c in enumerate(LABELS) if m >> i & 1)
        for m in sorted(sets, key=lambda x: (pop(x), x))
    ]


def characteristic_value(g, t):
    """Leibniz determinant of tI - L with exact integers."""
    n = len(g)
    mat = [
        [t - pop(row) if i == j else (row >> j) & 1 for j in range(n)]
        for i, row in enumerate(g)
    ]
    result = 0
    for sig in permutations(range(n)):
        value = prod(row[j] for row, j in zip(mat, sig))
        if not value:
            continue
        odd = sum(sig[i] > sig[j] for i, j in combinations(range(n), 2)) % 2
        result += -value if odd else value
    return result


def spectral(g, w):
    for t in range(-1, 7):  # eight distinct points determine degree at most seven
        common = t * (t - 3) * (t**3 - 12 * t * t + 44 * t - 49)
        require(
            characteristic_value(g, t) == common * (t * t - 5 * t + 5), "base Laplacian"
        )
        require(
            characteristic_value(w, t) == common * (t * t - 7 * t + 11),
            "upgrade Laplacian",
        )
    # Each pair (a,b) denotes a + b*phi where phi^2 = phi + 1.
    vec = [(1, 0), (-1, 0), (0, 0), (0, -1), (0, 1), (0, 0), (0, 0)]
    for i, row in enumerate(g):
        a, b = vec[i]
        got = tuple(
            pop(row) * v - sum(vec[j][k] for j in range(7) if row >> j & 1)
            for k, v in enumerate(vec[i])
        )
        require(got == (3 * a - b, 2 * b - a), "Fiedler equation with lambda = 3-phi")


def review_all():
    """Census of resulting graphs, then all possible insertions into eligible bases.

    Strict coordinate dominance excludes an interior optimizer. This is used
    only for rejection. The sole surviving profile gets its positive witness
    at 1/2, so no grid approximation or converse assumption is made.
    """
    totals = []
    for n in range(3, 8):
        pairs = list(combinations(range(n), 2))
        row = Counter(n=n, bases=0, moves=0, possible_violations=0)
        for m in range(n, len(pairs)):
            cap = census(n, m + 1, 0)
            front = {tuple(x["profile"]) for x in cap["maximal"]}
            for ds in degree_lists(n, 2 * m, 2):
                labelings = factorial(n) // prod(
                    factorial(c) for c in Counter(ds).values()
                )
                for g, mult in completions(ds):
                    if not profile(g)[-1]:
                        continue
                    moves = []
                    for i, j in pairs:
                        if not (g[i] >> j) & 1:
                            f = profile(add(g, i, j))
                            moves.append((kappa(f), f))
                    require(len(moves) == len(pairs) - m, "missing insertion")
                    weight = mult * labelings
                    row["bases"] += weight
                    row["moves"] += weight * len(moves)
                    largest = max(k for k, _ in moves)
                    for k, f in moves:
                        if k == largest or f not in front:
                            continue
                        require(
                            (n, m, k, largest, f) == (7, 10, 2, 3, Y),
                            "unexpected candidate",
                        )
                        require(sum(f) == cap["best"], "needs proof of global optimum")
                        row["possible_violations"] += weight
        require(
            row["possible_violations"] == (2520 if n == 7 else 0),
            "unexpected multiplicity",
        )
        totals.append(dict(row))
        print(
            n,
            "vertices.",
            row["bases"],
            "eligible labeled bases,",
            row["moves"],
            "insertions,",
            row["possible_violations"],
            "violations.",
        )
    return totals


def verify():
    base = example(3, 4)
    g = graph(7, base["base"])
    y, w = add(g, 0, 3), add(g, 3, 4)
    require([profile(h) for h in (g, y, w)] == [X, Y, W], "wrong profiles")
    require([kappa(f) for f in (X, Y, W)] == [2, 2, 3], "wrong connectivity")
    require(sorted(map(pop, g)) == [2, 2, 3, 3, 3, 3, 4], "base degrees")
    moves = base["insertions"]
    require(
        [r["insert"] for r in moves if r["connected_sets"] == 101] == [[0, 3], [1, 4]],
        "Y",
    )
    require([r["insert"] for r in moves if r["kappa"] > 2] == [[3, 4]], "W")
    for r in moves:
        graph_sets(add(g, *r["insert"]))
    both = graph_sets(y), graph_sets(w)
    diff = [named(both[i] - both[1 - i]) for i in range(2)]
    require(
        set(diff[0]) == {"A1", "AB1", "AC1", "A13", "A14", "ABC1", "A134"},
        "Y-only",
    )
    require(set(diff[1]) == {"12", "B12", "B123", "B124", "B1234"}, "W-only")
    require(tuple(a - b for a, b in zip(Y, W)) == (0, 0, 0, 3, 0, -1, 0, 0), "gap")
    spectral(g, w)
    print(
        "Profiles, all 128 survival patterns, the 12 disagreements, and both spectra verified."
    )
    print("Scores", *(sum(f) for f in (X, Y, W)), "out of 128.")
    cap = census(7, 11, 0)
    require(
        (cap["total"], cap["connected"], cap["best"], cap["at_half"])
        == (352716, 343140, 101, 651),
        "seven-vertex tally",
    )
    require(
        {tuple(r["profile"]): r["graphs"] for r in cap["maximal"]}
        == {Y: 35 * 12 + 21 * 11, W: 35 * 36},
        "incorrect undominated profiles",
    )
    print(
        "Global maximum",
        cap["best"],
        "among",
        cap["total"],
        "graphs,",
        cap["connected"],
        "connected.",
    )
    return dict(
        labels=list(LABELS),
        census=cap,
        only_Y=diff[0],
        only_W=diff[1],
        minimality=review_all(),
        **base,
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--save", action="store_true", help="regenerate seven.json")
    args = parser.parse_args()
    data = json.dumps(verify(), indent=2) + "\n"
    f = HERE / "seven.json"
    if args.save:
        f.write_text(data, encoding="utf-8")
    else:
        require(
            json.loads(data) == json.loads(f.read_text("utf-8")), "certificate mismatch"
        )
    print("Seven-vertex certificate verified.")
