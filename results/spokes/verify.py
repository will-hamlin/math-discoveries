"""Independent checks for extra leaves and the two-star puzzle."""
import argparse
import math
import re
from itertools import combinations
from pathlib import Path

import graph
import twins

HERE = Path(__file__).resolve().parent


def mex(values):
    return next(i for i in range(len(values)+1) if i not in values)


def at_vertices(edges):
    incidence = {}
    for i, (u, v) in enumerate(edges):
        for w in [u, v]:
            incidence[w] = incidence.get(w, 0) | (1 << i)
    return set(incidence.values())


def legal(edges):
    choices = set()
    for full in at_vertices(edges):
        take = full
        while take:
            choices.add(take)
            take = (take-1) & full
    return choices


def literal(edges):
    """Every edge is individually labeled. No XOR, symmetry or period rule."""
    sites = at_vertices(edges)
    # Choices at a smaller incident set are already included in a superset.
    masks = [x for x in sites if not any(x != y and x & y == x for y in sites)]
    tab = [0]*(1 << len(edges))
    for left in range(1, len(tab)):
        choices = set()
        for mask in masks:
            full = mask & left
            t = full
            while t:
                choices.add(tab[left ^ t])
                t = (t-1) & full
        tab[left] = mex(choices)
    return tab


def plain_spokes(s, root=0):
    return [(root, -i-1) for i in range(s)]


def path(n):
    return [(i, i+1) for i in range(n)]


def core_graphs(full):
    pool = list(combinations(range(4), 2))
    cases = 0
    for k in range(7):
        for edges in combinations(pool, k):
            cycle = graph.solve(edges)
            assert len(cycle.holes) <= k
            away = sum(0 not in edge for edge in edges)
            L = len(cycle.values)
            for s in range(L+cycle.period):
                assert s-away <= cycle.value(s) <= s+k
            for s in range(6 if full else 4):
                assert cycle.value(s) == literal(list(edges) + plain_spokes(s))[-1]
                cases += 1
    print(f"All 64 labeled cores on four vertices, {cases} direct comparisons passed.")


def raw(max_s, max_n):
    """Direct star recursion with all previous spoke counts and tail lengths."""
    rows = []
    for s in range(max_s+1):
        row = [s]
        rows.append(row)
        for n in range(1, max_n+1):
            choices = {r[n] for r in rows[:-1]}
            choices.update(r ^ rows[0][n-1] for r in range(s+1))
            for d in (1, 2):
                choices.update(row[i] ^ rows[0][n-i-d] for i in range(n-d+1))
            row.append(mex(choices))
    return rows


def masks(s):
    ans = set()
    for _, r, start, d, count in twins.cuts(s):
        tail = ((1 << d)-1) << (s+start-1) if d else 0
        picks = {tail | sum(1 << i for i in c) for c in combinations(range(s), r)}
        assert len(picks) == count and ans.isdisjoint(picks)
        ans.update(picks)
    return ans


def twin_edges(s):
    return plain_spokes(s) + path(5) + [(10, 11+i) for i in range(s)]


def check_twins(data, full):
    states = 0
    for s in range(7 if full else 5):
        edges = twin_edges(s)
        tab = literal(edges)
        states += len(tab)
        assert tab[-1] == (data[s][5] ^ s)
        assert masks(s) == {m for m in legal(edges) if tab[-1-m] == 0}
    print(f"Played both stars together on {states:,} labeled positions.")
    for s in range(17):
        all_moves = legal(twin_edges(s))
        assert len(all_moves) == twins.total(s)
        wins = set()
        for m in all_moves:
            r = s-(m & ((1 << s)-1)).bit_count()
            other = s-(m >> (s+5)).bit_count()
            bits = (m >> s) & 31
            segments = f"{bits:05b}"[::-1].split("1")
            result = other ^ data[r][len(segments[0])]
            for segment in segments[1:]:
                result ^= data[0][len(segment)]
            if not result:
                wins.add(m)
        assert wins == masks(s)
        assert (s % 4 == 2) == (not wins)
        if s:
            assert (s == 12) == (len(wins) == 1)
    assert [len(masks(s)) for s in (8, 12, 16)] == [71, 1, 4369]
    assert masks(12) == {1 << 14} and twins.total(12) == 12294
    if full:
        # Check the larger component of the puzzle by literal play.
        edges = plain_spokes(12) + path(5)
        tab = literal(edges)
        assert tab[-1] == 17
        assert {m for m in legal(edges) if tab[-1-m] == 12} == {1 << 14}
        print("Direct play on all 131,072 subgraphs of the 17-edge component passed.")
    print("All labeled opening sets through 16 spokes per side agree.")
    print("At 12 spokes only the middle edge wins out of 12,294 moves.")


def check_table(data):
    lines = (HERE/"periods.txt").read_text(encoding="ascii").splitlines()
    assert lines[0] == "length period onset minimum maximum missing joint cutoff"
    table = [tuple(map(int, row.split())) for row in lines[1:]]
    assert len(table) == 2049
    P, A = 16, 0
    for n, (j, p, a, lo, hi, gaps, joint, cutoff) in enumerate(table):
        assert j == n and p > 0 and a >= 0 and -7 <= lo <= hi <= n and 0 <= gaps <= n
        assert p & (p-1) == 0 and (p == 2048) == (n >= 144)
        P, A = math.lcm(P, p), max(A, a)
        assert (P, A) == (joint, cutoff)
        if n <= 10:
            c = graph.solve(path(n))
            v = [x-i for i, x in enumerate(c.values)]
            assert (p, a, lo, hi, gaps) == (c.period, c.onset, min(v), max(v), len(c.holes))
            assert all(c.value(s) == r[n] for s, r in enumerate(data))
    assert (P, A) == (2048, 427304)
    source = (HERE/"lean"/"Grid.lean").read_text(encoding="utf-8")
    sample = {int(j): int(w, 16) for j, w in re.findall(r"\| (\d+) => 0x([0-9a-f]+)", source)}
    assert len(sample) == 9
    for s in range(9):
        assert sample[s] == sum(v << (6*j) for j, v in enumerate(data[s][:35]))
    assert data[8][34] == 1
    for s, row in enumerate(data):
        assert row[5] == s+twins.bonus(s)
    assert graph.solve(path(5)).holes == (0, 1, 12)
    for s in (10**20+1, 10**47+2, 10**100, 10**100+3):
        assert graph.solve(path(5)).value(s) == s+twins.bonus(s)
    print("Table summaries, Lean fields and exact additive periods through ten edges passed.")


def main():
    if not __debug__:
        raise SystemExit("Use Python without -O")
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--full", action="store_true", help="check larger labeled graphs")
    args = p.parse_args()
    data = raw(160, 40)
    check_table(data)
    core_graphs(args.full)
    check_twins(data, args.full)


if __name__ == "__main__":
    main()
