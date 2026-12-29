"""Check the published tree counts, examples, opening values and finite table."""
import argparse
from collections import Counter
from pathlib import Path
import re

import forest
import layers
import literal


def puzzle():
    left, a = literal.board(5, [1, 1])
    right, b = literal.board(4, [1, 2])
    u, v, searched = literal.combined(left, right)
    assert u == [] and v == [7] and b[7] == "branch 2"
    assert literal.solve(left)[0] == 2 and literal.solve(right)[0] == 3
    assert layers.pair(998, 1499) == (500000, 2, 998)
    print(f"Only the right two-tip branch wins. Examined {searched:,} paired positions.")
    print("The large family has 1,000,000 openings at k=998 and 1,499 direct leaves.")


def table():
    source = (Path(__file__).resolve().parent / "lean" / "Scores.lean").read_text(encoding="utf-8")
    packed = re.findall(r"^\s*\| (\d+) => 0x([0-9a-f]+)$", source, re.M)
    assert len(packed) == 64
    for i, (index, entry) in enumerate(packed):
        arms = tuple(j+1 for j in range(6) if (i >> j) & 1)
        values = [min(7, layers.row(arms, f)[0]) for f in range(7)]
        assert int(index) == i
        assert int(entry, 16) == sum(v << (3*f) for f, v in enumerate(values))
    print("All 448 entries in the capped Lean table agree with uncapped play.")


def check(d, arms, g):
    f, a, b = d, arms.count(1), arms.count(2)
    assert (g == 0) == (f == 0)
    assert (g == 1) == (f == 1 and a % 2 == 0)
    assert (g == 2) == ((f == 1 and a % 2 == 1 and (a > 1 or b % 2 == 1)) or
                        (f == 2 and a == 0 and b % 2 == 0))


def census(full):
    limit = 32 if full else 23
    generated = set(forest.grow(limit))
    total = 0
    first = {}
    at_seven = Counter()
    explicit = 0
    for n in range(1, limit+1):
        for d, arms in layers.shapes(n):
            total += 1
            generated.remove((n, d, arms))
            options = list(layers.openings(d, arms))
            assert sum(count for name, v, count in options) == n
            values = {name: v for name, v, count in options}
            check(d, arms, values["hub"])
            assert forest.ratings(d, arms) == values
            k = layers.value(d, arms)
            assert literal.mex(set(values.values())) == k
            first.setdefault(k, n)
            if k >= 4:
                assert 2*n >= k*(k-1)+4
                if 2*n == k*(k-1)+4:
                    assert (k, d, arms) == (7, 2, (1, 2, 3, 4, 5))
            if k >= 7:
                assert k == 7
                at_seven[n] += 1
            if n <= (12 if full else 10):
                g, names = literal.board(d, arms)
                assert literal.solve(g) == (k, tuple(values[t] for t in names))
                explicit += 1
    assert not generated
    assert total == (35471 if full else 4508), total
    assert at_seven == ({23: 1, 31: 4, 32: 3} if full else {23: 1})
    assert first == dict(enumerate([2, 1, 5, 7, 10, 17, 20, 23]))
    print(f"All opening scores agree for {total:,} centered trees through {limit} dots.")
    print(f"Literal labeled check on all {explicit:,} smaller profiles.")
    print("First orders for values 0 through 7:", [first[i] for i in range(8)])
    print("Counts at seven by order:", dict(at_seven))


def graphs(full):
    for n, values, stats in literal.sweep(7 if full else 6):
        assert sum(values.values()) == [0, 1, 1, 2, 6, 21, 112, 853][n]
    if full:
        assert stats == dict(graphs=996, moves=648786, positions=77442,
                             equal=5042, saturated=10105, converse_fails=533)
    print("Free-site checks:", dict(stats))


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--full", action="store_true", help="extend tree and connected graph sweeps")
    args = cli.parse_args()
    if not __debug__:
        raise SystemExit("Enable Python assertions")
    puzzle()
    table()
    census(args.full)
    graphs(args.full)
    print("All tree-value computations passed.")


if __name__ == "__main__":
    main()
