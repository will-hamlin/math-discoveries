"""Check the arms, the Lean data, the general extension rule and both tree counts."""
from functools import cache
import argparse
import itertools
import re
import subprocess
from pathlib import Path

import arms
import census
from census import literal

HERE = Path(__file__).resolve().parent


def brute(row):
    """Direct minimax with a coin pile. No game values."""
    @cache
    def lost(p, n):
        for used in range(1, 1 << len(row)):
            q = tuple(x-((used >> i) & 1) for i, x in enumerate(p))
            if min(q) >= 0 and lost(q, n):
                return False
        return all(not lost(p, j) for j in range(n))

    for p in itertools.product(*(range(x+1) for x in row)):
        for n in range(sum(row)+2):
            assert lost(p, n) == (arms.value(p) == n)
    return lost.cache_info().currsize


def arm_checks(full):
    paper = (HERE/"PROOF.md").read_text(encoding="utf-8")
    for a in (0, 1):
        for b in range(3):
            numbers = [arms.value((a, b, c)) for c in range(5)]
            assert f"| ({a},{b}) | "+" | ".join(map(str, numbers))+" |" in paper
    choices = ["A", "AC", "ABC", "AB", "B", "BC", "C"]
    for i, s in enumerate(choices):
        assert list(arms.winning((1, 2, 4), i)) == ["mark "+s]
    assert list(arms.winning((1, 2, 4), 7)) == []
    assert list(arms.winning((1, 2, 4), 8)) == ["take 1 coin"]
    for d in range(1, (6 if full else 4)+1):
        row = tuple(1 << i for i in range(d))
        assert [v for v, _ in arms.menu(d)] == list(range(2**d-1))
        assert arms.value(row) == 2**d-1
    print("All first moves checked through", d, "arms.")
    states = sum(brute(tuple(1 << i for i in range(d))) for d in range(1, (4 if full else 3)+1))
    print(states, "arm and coin states checked by literal play.")


def certificates():
    count = cases = 0
    for file in ["Sixteen", "ThreeArms", "Spectrum"]:
        src = (HERE/"lean"/(file+".lean")).read_text(encoding="utf-8")
        for n, desc, word, width in re.findall(
                r"def (?:g|tree) : Rows (\d+) := (.*?)def data : Nat := 0x([a-f0-9]+)"
                r"\s+def book : Book (\d+)", src, re.S):
            n, packed, w = int(n), int(word, 16), int(width)+1
            graph = tuple(sum(1 << int(i) for i in line.split(",") if i)
                          for line in re.findall(r"=> \[([0-9,]*)\]", desc))
            assert len(graph) == n
            assert all(row.bit_count() <= 3 for row in graph)
            records = {}
            for index in range(w):
                for j in range(4):
                    a = packed & ((1 << 20)-1)
                    packed >>= 20
                    if a:
                        mask, value = divmod(a, 16)
                        assert mask not in records and mask % w == index and 0 < mask < 1 << n
                        records[mask] = value
            assert packed == 0
            reached = {}

            @cache
            def solve(p):
                v = literal.mex({solve(q) for q in literal.transitions(graph, p)})
                if p:
                    reached[p] = v
                return v

            v = solve(0)
            assert records == reached
            if file == "Sixteen":
                assert v == 8 and len(records) == 537
                assert [solve(1 << i) for i in range(n)] == [5,1,4,0,0,6,0,0,2,0,3,2,7,1,1,1]
            elif file == "ThreeArms":
                assert solve(1) == 7
                assert sorted((solve(q), q) for q in literal.transitions(graph, 1)) == list(
                    enumerate([3,19,23,7,5,21,17]))
            else:
                assert v == cases-2
            count += len(records)
            cases += 1
            solve.cache_clear()
    assert cases == 10
    print("All", count, "packed scores verified across", cases, "boards.")


def games(limit):
    """All directed game graphs whose moves go to smaller labels."""
    count = 0
    for n in range(1, limit+1):
        for masks in itertools.product(*(range(1 << i) for i in range(n))):
            original, extra, heights = [], [], []
            for i, mask in enumerate(masks):
                children = [j for j in range(i) if mask >> j & 1]
                h = 1+max((heights[j] for j in children), default=-1)
                g = literal.mex({original[j] for j in children})
                row = []
                for a in range(n+3):
                    options = {extra[j][a] for j in children}
                    if a:
                        options.add(row[-1])
                        options.update(extra[j][a-1] for j in children)
                    v = literal.mex(options)
                    if a >= h:
                        assert v//2 == g
                    if a > h:
                        assert {row[-1], v} == {2*g, 2*g+1}
                    if g == h and a < h:
                        assert v < 2*g
                    row.append(v)
                original.append(g)
                extra.append(row)
                heights.append(h)
            count += 1
    print("Unit chain theorem checked on", count, "ordered game graphs.")


def rows(data):
    return [tuple(map(int, r.split())) for r in data.splitlines() if r.strip()]


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions for these tests")
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--full", action="store_true")
    cli.add_argument("--direct", type=Path, help="also run the compiled direct.cpp")
    args = cli.parse_args()
    arm_checks(args.full)
    certificates()
    games(6 if args.full else 5)
    saved = rows((HERE/"census.txt").read_text())
    assert len(saved) == 32
    assert [sum(sum(r[1:]) for r in saved[j::2]) for j in (0, 1)] == [32508, 4643]
    assert all(r[-1] == 0 for r in saved[:-2])
    assert saved[-2][-1] == saved[-1][-1] == 1
    for j in range(2):
        first = [next(r[0] for r in saved[j::2] if r[k+1]) for k in range(9)]
        assert first == [2, 1, 5, 7, 9, 9, 11, 14, 16]
    n = 16 if args.full else 12
    assert list(census.survey(n)) == saved[:2*n]
    print("Forest recurrence matches both census rows through size", n)
    if args.direct:
        raw = subprocess.check_output([str(args.direct.resolve())], text=True)
        assert rows(raw) == saved
        print("All 32 rows independently verified by direct.cpp")


if __name__ == "__main__":
    main()
