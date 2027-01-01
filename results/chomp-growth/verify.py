"""Independent finite tests of the rules, the two sequences and weighted estimates."""

from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import comb

if not __debug__:
    raise SystemExit("Run without -O to enable all checks")


def direct(n):
    """Evaluate each board after all its safe children in lexicographic order."""
    lost = set()
    for p in range(1, n + 1):
        for q in range(p + 1):
            for r in range(q + 1):
                if any((x, min(x, q), min(x, r)) in lost for x in range(1, p)):
                    continue
                if any((p, x, min(x, r)) in lost for x in range(q)):
                    continue
                if any((p, q, x) in lost for x in range(r)):
                    continue
                lost.add((p, q, r))
    return lost


def table(n):
    """Independent positive mex construction by row. Index entries by f[r][q]."""
    seeds = 0
    columns = [1] * (n + 1)
    f = []
    for r in range(n + 1):
        history = seeds
        row = [None] * r
        frozen = None
        for q in range(r, n + 1):
            if frozen is None:
                available = ~(history | columns[q])
                bit = available & -available
                p = bit.bit_length() - 1
                assert p >= q
                if p == q:
                    frozen = p
                history |= bit
            else:
                p = frozen
            columns[q] |= 1 << p
            row.append(p)
        seeds |= 1 << row[r]
        f.append(row)
    return f


def compare(n, f):
    expected = direct(n)
    obtained = {(f[r][q], q, r) for r, q in combinations_with_replacement(range(n + 1), 2)
                if q <= f[r][q] <= n}
    assert obtained == expected
    print(f"Direct comparison through width {n}: {comb(n + 3, 3) - 1:,} boards, "
          f"{len(expected):,} losing.")


def sequences(f):
    n = len(f) - 1
    d = [row[r] for r, row in enumerate(f)]
    starts = {row[-1]: r for r, row in enumerate(f) if row[-1] <= n}
    a = [0]
    assert len(set(d)) == len(d)
    assert set(range(1, n + 1)) == {x for x in d if x <= n} ^ starts.keys()
    for q in range(1, n + 1):
        a.append(a[-1] + (q in starts))
    owners = {p: t for t, p in enumerate(d)}
    for q in range(n + 1):
        col = {f[r][q]: r for r in range(q + 1)}
        assert len(col) == q + 1 and max(col) == d[q]
        assert 2 * q + 1 - a[q] <= d[q] <= 2 * q + 1
        assert 2 * a[q] <= q
        assert sum(p <= q for p in col) == a[q]
        assert q not in starts or col[q] == starts[q]
        for p, r in col.items():
            if p in owners and owners[p] < q:
                t = owners[p]
                assert r < t and t < f[r][t] and q < p
    for j, (p, r) in enumerate(sorted(starts.items()), 1):
        assert r < p < d[r] and r < 2 * j
        assert sum(d[q] > p for q in range(p)) == j
    print("q    D(q)  A(q)  crossings in indices 1 through q (diagonal, starts)")
    for q in (10, 50, 100, 500, 1000):
        if q <= n:
            high = sum(1621 * t < 1000 * d[t] for t in range(1, q + 1))
            many = sum(191 * t < 500 * a[t] for t in range(1, q + 1))
            print(f"{q:4d} {d[q]:5d} {a[q]:5d} {high:6d} {many:6d}")
    return d, a, starts


def weighted(f, d, a, starts, n):
    """Use exact arithmetic. Classify all rows below n by looking through 2n+1."""
    assert len(f) > 2 * n + 1
    final = {r: p for p, r in starts.items() if r < n}
    owners = {p: t for t, p in enumerate(d)}
    edges = [(owners[p], q, r) for q in range(n) for r in range(q)
             if (p := f[r][q]) in owners and owners[p] < q]
    assert len({(r, t) for t, q, r in edges}) == len(edges)
    assert len({(r, q) for t, q, r in edges}) == len(edges)
    assert len({(t, q) for t, q, r in edges}) == len(edges)
    short = [(t, q) for t, q, r in edges if r in final]
    assert all(q < final[r] for t, q, r in edges if r in final)
    C = F(1621, 1000)
    for k in (1, 17, n, 10007):
        h = lambda t: t + k
        w = [F(1, h(t) * (h(t) + 1)) for t in range(n)]
        L = sum(F(1, h(t)) for t in range(n))
        X = sum(F(1, h(d[t])) for t in range(n))
        V = sum((t - a[t]) * w[t] for t in range(n))
        B = sum(w[t] for t, q, r in edges)
        R = sum(w[t] for t, q in short)
        lag = R - sum(w[q] for t, q in short)
        assert B <= V <= X and B - R <= L / 2
        assert 19 * R - L <= 100 * lag
        for c in (C, F(809, 500)):
            b = 1 - 1 / c
            E = sum(max(h(d[t]) - c * h(t), 0) * w[t] for t in range(n))
            Z = sum(max(a[t] - (2 - c) * t, 0) * w[t] for t in range(n))
            assert lag <= (C**2 - 1) * (X - B) + 8 * E
            assert X / b - L - 7 - 14 * E <= B
            assert (c - 1) * L - Z - 2 <= X
            assert L - c * X <= E <= 2 * (L - c * X) + 2 * Z + 2
    print(f"N={n}: {len(edges):,} edges, {len(short):,} on finite rows. "
          "Exact comparisons passed for four shifts.")


if __name__ == "__main__":
    f = table(1000)
    compare(60, f)
    d, a, starts = sequences(f)
    assert d[:11] == [1, 3, 4, 6, 8, 10, 11, 13, 15, 16, 18]
    assert sorted(starts)[:10] == [2, 5, 7, 9, 12, 14, 17, 19, 22, 23]
    for n in (24, 120, 256):
        weighted(f, d, a, starts, n)
