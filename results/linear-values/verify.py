"""Checks for the six-dot puzzle, the implicit construction and the tree count."""
import argparse
import itertools
import re
import sys
from collections import Counter
from pathlib import Path

import build
import puzzle

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent/"tree-values"))
import literal


def board(line):
    return literal.graph(6, [(ord(a)-65, ord(b)-65) for a, b in (*puzzle.OLD, line)])


def puzzle_test():
    bets = ["CD CF DE", "BE BF", "AE AF BC BD", "EF"]
    assert sorted(" ".join(bets).split()) == list(puzzle.LINES)
    src = (HERE/"lean"/"Lines.lean").read_text(encoding="utf-8")
    rows = [int(s, 16) for s in re.findall(r"=> 0x([0-9a-f]+)", src)]
    assert len(rows) == 10
    for line, packed in zip(puzzle.LINES, rows):
        g = board(line)
        moves, value, loss = puzzle.board(line)
        values = puzzle.scores(line)
        assert sum(v << (3*p) for p, v in enumerate(values)) == packed
        assert all(v < 8 for v in values)
        assert literal.solve(g) == (values[0], tuple(values[1 << i] for i in range(6)))
        assert line in bets[values[0]].split()
        for m in range(64):
            p = frozenset(c for i, c in enumerate(puzzle.DOTS) if m >> i & 1)
            options = literal.transitions(g, m)
            assert set(options) == {sum(1 << (ord(c)-65) for c in q) for q in moves(p)}
            assert value(p) == literal.mex({values[q] for q in options})
            for n in range(7):
                assert loss(p, n) == (n == value(p))
    assert puzzle.responses("EF", "A", 3) == ["mark CD"]
    for x, n in zip("BCDEF", [3, 2, 2, 1, 1]):
        assert f"take {n} coin(s)" in puzzle.responses("EF", x, 3)
    for n, dots in enumerate(["B", "CD", "EF"]):
        assert puzzle.responses("EF", "", n) == ["mark "+x for x in dots]
    print("10 lines, 640 states, 4,480 board/coin pairs and all nine first replies checked.")


def census(limit):
    gmin, tmin = {}, {}
    for n, level in literal.connected(limit):
        assert len(level) == [0, 1, 1, 2, 6, 21, 112, 853][n]
        hist = Counter()
        for g in level:
            v = literal.solve(g)[0]
            e = sum(row.bit_count() for row in g)//2
            hist[e, v] += 1
            gmin.setdefault(v, n)
            if e == n-1:
                tmin.setdefault(v, n)
        if n == 6:
            assert hist[6, 3] == 1 and literal.canonical(board("EF")) in level
            assert sum(c for (e, v), c in hist.items() if v == 3) == 4
        if n == 7:
            assert hist[6, 3] == 2
    assert [gmin[v] for v in range(4)] == [2, 1, 5, 6]
    assert [tmin[v] for v in range(3)] == [2, 1, 5]
    assert tmin.get(3, 7) == 7
    assert literal.solve(literal.board(1, [1, 2])[0])[0] == 3
    print(f"All connected shapes through {limit} dots. First size for 3 is 6, or 7 on trees.")


def labeled():
    """Independent of the classification up to isomorphism. No graph canonicalization."""
    checked = 0
    for n, total in enumerate([1, 1, 4, 38, 728, 26704], 1):
        pairs = list(itertools.combinations(range(n), 2))
        found = Counter()
        for mask in range(1 << len(pairs)):
            if mask.bit_count() < n-1:
                continue
            a = [set() for _ in range(n)]
            for i, (u, v) in enumerate(pairs):
                if mask >> i & 1:
                    a[u].add(v)
                    a[v].add(u)
            seen = {0}
            for _ in range(n-1):
                seen |= set.union(*(a[x] for x in seen))
            if len(seen) != n:
                continue
            # Enumerate sets of occupied dots from large to small, no recursive solver.
            score = {}
            for d in range(n, -1, -1):
                for row in itertools.combinations(range(n), d):
                    p = frozenset(row)
                    ready = set.union(*(a[x] for x in p))-p if d else range(n)
                    reachable = {score[p.union(move)]
                                 for size in range(1, (len(ready) if d else 1)+1)
                                 for move in itertools.combinations(ready, size)}
                    score[p] = min(set(range(n+1))-reachable)
            v = score[frozenset()]
            found[v] += 1
            if v >= 3:
                assert n == 6 and v == 3 and mask.bit_count() > 5
                if mask.bit_count() == 6:
                    # Degree pattern and absence of triangles/squares force a 5-cycle.
                    assert sorted(map(len, a)) == [1, 2, 2, 2, 2, 3]
                    assert all(not (a[x] & a[y]) for x in range(n) for y in a[x])
                    assert all(len(a[x] & a[y]) <= 1 for x, y in pairs)
        assert sum(found.values()) == total
        checked += total
    print(checked, "connected labeled graphs through 6 vertices, independently checked.")


def words(limit):
    src = (HERE/"lean"/"Letters.lean").read_text(encoding="utf-8")
    for q in (4, 8):
        rows = [[build.mul(i, j, q) for j in range(q)] for i in range(q)]
        for row in rows:
            assert "#["+",".join(map(str, row))+"]" in src
        for a, b in itertools.combinations(rows, 2):
            assert len({x ^ y for x, y in zip(a, b)}) == q
        for e in range(1, limit+1):
            t = 1 << e
            code = [[build.letter(j, x, t, q) for x in range(t)] for j in range(t)]
            assert all(a != b for a, b in zip(*code[:2]))
            for a, b in itertools.combinations(code, 2):
                assert q*sum(i == j for i, j in zip(a, b)) <= t


def inspect(a):
    t, b, d = a.t, a.b, a.d
    H, R = [], []
    for j in range(t):
        h = {x for x in range(b) if not a.adjacent(j, t+x)}
        r = {x for x in range(d) if not a.adjacent(j, t+b+x)}
        assert len(h) == b-a.m-j and len(r) == a.r*t
        assert len(h) <= len(r) < d and len(h)+len(r) > a.m+j
        for u, v in zip(H, R):
            assert 4*len(h & u) <= a.c*t and 8*len(r & v) <= a.r*t
            assert 2*len(h & u)+len(r & v) <= min(len(h), len(u))
        H.append(h)
        R.append(r)
    assert not H[0] & H[1] and not R[0] & R[1]


def parameters(stop):
    pads = 0
    for n in range(225, stop+1):
        t = 8
        while 56*t < n:
            t *= 2
        p, m = (n-1)//t, n-t
        assert 28 <= p <= 55
        h = (p-1)//3
        floor = m+h*t
        special = n+(h-1)*t+8*(p+3-h)*t-1
        for k in {n, floor-1, floor, special-1, special, special+1}:
            a = build.large(0, n, k)
            assert (a.m, a.t) == (m, t)
            assert a.b > k or a.b+t <= k
            assert 4*a.c*t <= a.b <= 2*m and a.d > a.b
            assert a.order != k+1 and a.r >= a.c and a.r+8 <= 4*a.c
            assert a.c+a.r == p+2 and 3*a.order <= (20*p+96)*t
            if a.pad:
                assert a.order == k+2
                pads += 1
        assert pads == n-224
    print("Block boundary checks through", stop, "including", pads, "forced pads.")


def complete(k):
    g = build.Construction(k)
    assert k <= g.order <= 310*k
    ptr = k+2
    end = 0
    for a in sorted(g.parts, key=lambda part: part.m):
        assert a.m == end
        end += a.t
    assert end == k
    for a in g.parts:
        assert a.start == ptr
        ptr += a.order
        for i in (a.start, ptr-1):
            assert g.edge(0, i) and g.edge(i, 0) and not g.edge(i, i)
            assert not g.edge(i, k+1) and not g.edge(i, a.start-1)
    assert ptr == g.order
    for x in [0, k//2, k-1]:
        assert any(g.opening(x) == a.start+x-a.m for a in g.parts if a.m <= x < a.m+a.t)
    if k <= 3:
        edges = [(i, j) for i, j in itertools.combinations(range(g.order), 2) if g.edge(i, j)]
        v, s = literal.solve(literal.graph(g.order, edges))
        assert v == k and all(s[g.opening(i)] == i for i in range(k))
    if k == 2**64:
        assert g.order == 5433430820835918042970


def costs():
    # Local slope and telescoping identity. Check the entropy cost for small trees.
    credit = lambda p: 10*(p-27)*(55-p)
    for p in range(28, 56):
        assert credit(p)+20*p+96 == 926+credit(p-1)
    forms = [1]
    for n in range(1, 5):
        forms.append(sum(forms[i]*forms[n-1-i] for i in range(n)))
    assert forms == [1, 1, 2, 5, 14]
    fees = [12, 6, 4, 2, 1]
    assert sum(i*j for i, j in zip(forms, fees)) == 50
    for s, fee in enumerate(fees, 1):
        assert all((m+1)**6 <= 2**(m*s+fee) for m in range(11))
    assert 12**6 <= 2*11**6


def main():
    if not __debug__:
        raise RuntimeError("Checks require assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true")
    full = parser.parse_args().full
    puzzle_test()
    census(7 if full else 6)
    if full:
        labeled()
    costs()
    parameters(32768 if full else 1024)
    words(8 if full else 6)
    for n, k in [(225, 225), (343, 511), (448, 448), (449, 50000), (897, 897)]:
        inspect(build.large(0, n, k))
    for k in [1, 2, 3, 4, 224, 225, 448, 449, 5555, 1000000, 2**64, 10**100]:
        complete(k)
    print("All construction and tree-cost tests passed.")


if __name__ == "__main__":
    main()
