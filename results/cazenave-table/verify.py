"""Check the finite parts of the four arguments. Standard library only.

Comparisons use exact rational bounds, except where a line says "numerical".
The general theorems are proved in the notes and in Lean, not here.
"""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from math import isqrt, log, sqrt

N = 10**30


def low(x):
    """A rational lower bound for the square root of a nonnegative rational."""
    x = Q(x)
    return Q(isqrt(x.numerator * N * N // x.denominator), N)


def high(x):
    return low(x) + Q(1, N)


def log_low(x, terms=60):
    """A lower bound for log x with x >= 1, from the series of 2 atanh."""
    z = Q(x - 1, x + 1)
    return 2 * sum(z ** (2 * j + 1) / (2 * j + 1) for j in range(terms))


def log_high(x, terms=60):
    z = Q(x - 1, x + 1)
    tail = 2 * z ** (2 * terms + 1) / ((2 * terms + 1) * (1 - z * z))
    return log_low(x, terms) + tail


def distances(adj):
    table = []
    for start in range(len(adj)):
        seen = {start: 0}
        queue = [start]
        for u in queue:
            for v in adj[u]:
                if v not in seen:
                    seen[v] = seen[u] + 1
                    queue.append(v)
        table.append(seen)
    return table


def above(adj, t):
    """Bound the number of adjacency eigenvalues exceeding t from above.

    Count positive pivots of A - tI. Lowering t can only increase the count,
    so a zero pivot is avoided by moving t down slightly.
    """
    n = len(adj)
    while True:
        a = [[Q(int(j in adj[i])) - (t if i == j else 0) for j in range(n)] for i in range(n)]
        count = 0
        for i in range(n):
            p = a[i][i]
            if p == 0:
                break
            count += p > 0
            for j in range(i + 1, n):
                f = a[j][i] / p
                if f:
                    for k in range(i, n):
                        a[j][k] -= f * a[i][k]
        else:
            return count
        t -= Q(1, 10**9 + 7)


def small_graphs(top=6):
    """Test all four inequalities on every labelled connected graph."""
    logs = {d: log_high(d) for d in range(1, top)}
    root = {k: low(Q(1, k)) for k in range(1, top * top)}
    seen = Counter()
    for n in range(2, top + 1):
        pairs = list(combinations(range(n), 2))
        for mask in range(1 << len(pairs)):
            edges = [e for i, e in enumerate(pairs) if mask >> i & 1]
            if len(edges) < n - 1:
                continue
            adj = [set() for _ in range(n)]
            for u, v in edges:
                adj[u].add(v)
                adj[v].add(u)
            table = distances(adj)
            if len(table[0]) < n:
                continue
            seen["connected"] += 1
            far = [max(row.values()) for row in table]
            deg = [len(a) for a in adj]
            R = sum(root[deg[u] * deg[v]] for u, v in edges)
            top_log = logs[max(deg)]
            assert 1 + R > min(far) + top_log, "row 11"
            assert 2 * R > max(far) + top_log, "row 22"
            if len(edges) == len(pairs):
                seen["complete"] += 1  # 2R = n and the top eigenvalue is n-1
            else:
                assert above(adj, 2 * R - 1) == 0, "row 10 lower bound"
            if len(edges) == n - 1 and max(deg) == n - 1 and n > 2:
                seen["stars"] += 1  # R^2 = n-1 and the second eigenvalue is 0
            else:
                assert above(adj, R * R - (n - 1)) <= 1, "row 1"
    print(f"Orders 2 to {top}: {seen['connected']:,} labelled connected graphs satisfy rows 1, 11, 22")
    print(f"  and 2R - rho >= 1. Equality cases: {seen['stars']} stars, {seen['complete']} complete graphs.")


def two_branches(k, m):
    """A clique with two connectors, each joined to m clique vertices and one leaf."""
    adj = [set(range(k)) - {i} for i in range(k)] + [set() for _ in range(4)]
    for side in (0, 1):
        hub, leaf = k + side, k + 2 + side
        for v in [*range(side * m, side * m + m), leaf]:
            adj[hub].add(v)
            adj[v].add(hub)
    return adj


def branch_index(k, m):
    """Upper bound for R by grouping edges according to their endpoint degrees."""
    core, joined = k - 2 * m, 2 * m
    return (
        Q(core * (core - 1), 2 * (k - 1))
        + core * joined * high(Q(1, k * (k - 1)))
        + Q(joined * (joined - 1), 2 * k)
        + joined * high(Q(1, k * (m + 1)))
        + 2 * high(Q(1, m + 1))
    )


def row_10():
    for q in (2, 3):
        k, m = q**4, q**2
        adj = two_branches(k, m)
        far = [max(row.values()) for row in distances(adj)]
        assert (min(far), max(far)) == (3, 5)
        direct = sum(
            high(Q(1, len(adj[u]) * len(adj[v]))) for u in range(k + 4) for v in adj[u] if u < v
        )
        assert abs(direct - branch_index(k, m)) < Q(1, 10**6)
    for q in range(82, 201):
        k, m = q**4, q**2
        # rho >= k-1, by the constant vector on the clique
        assert 2 * branch_index(k, m) - (k - 1) < log_low(3)
    print("Row 10: the bound fails at radius 3 for clique sizes q^4, 82 <= q <= 200.")


def mul(a, b):
    out = [Q(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out


def add(*terms):
    size = max(len(p) for _, p in terms)
    return [sum((c * p[i] for c, p in terms if i < len(p)), Q(0)) for i in range(size)]


def power(p, n):
    out = [Q(1)]
    for _ in range(n):
        out = mul(out, p)
    return out


def moved(p, top, bottom):
    """Numerator of p(top/bottom), each a polynomial in y."""
    n = len(p) - 1
    return add(*((c, mul(power(top, i), power(bottom, n - i))) for i, c in enumerate(p)))


def scalar_polynomials():
    """Rebuild the polynomial tables of rows 11 and 22 from their definitions."""

    def build(a, B, z, g, shift, scale):
        gap = add((a, z), (-1, g))
        excess = add((a, z), (-2, g))
        rest = add((1, mul(z, z)), (-shift, [Q(1)]))
        return add((4 * scale, mul(gap, rest)), (-B * scale, mul(excess, excess)))

    z, g = [Q(1, 2), Q(0), Q(1, 2)], [Q(-23, 100), Q(1)]
    table = {
        (Q(10, 7), 100): [3500, -4900, -238373, 1390200, -2790246, 2326100, -698819],
        (Q(12, 7), 50): [4200, -4900, -166273, 830200, -1543546, 1315300, -451677],
    }
    for (a, B), want in table.items():
        p = build(a, B, z, g, Q(3, 2), 4900)
        assert p[::-1] == want, "row 11 coefficients"
        assert min(moved(p, [Q(3, 2), Q(4)], [Q(1), Q(1)])) > 0
        assert min(moved(p, [Q(4), Q(1)], [Q(1)])) > 0

    z, g = [Q(1, 2), Q(0), Q(1, 6)], [Q(-1, 3), Q(2, 3)]
    table = {
        (Q(10, 7), 120, 4): (
            [621450, 3115368, 6337086, 6552720, 3584758, 974376, 101410],
            [35, 1162, 7324, 8868, 20499, 306666, 621450],
        ),
        (Q(12, 7), 72, 3): (
            [249615, 1164888, 2627667, 2726244, 1321056, 303696, 27108],
            [42, 1414, 12391, 41772, 60828, 110934, 249615],
        ),
    }
    for (a, B, t), (near, far) in table.items():
        p = build(a, B, z, g, Q(1), 1323)
        assert moved(p, [Q(t), Q(6)], [Q(1), Q(1)])[::-1] == near, "row 22 coefficients"
        assert moved(p, [Q(6), Q(1)], [Q(1)])[::-1] == far, "row 22 coefficients"
    print("Rows 11 and 22: all polynomial tables rebuilt, and every certificate coefficient is positive.")


# first and last degree, gain q, ordinary cost A, special cost C, beta
ROWS = [
    (2, 2, 1.0, 0, 0, 0.11),
    (3, 3, 1.2, 0, 0, 0.11),
    (4, 4, 1.29, 0, 0, 0.11),
    (5, 5, 1.32, 0, 0, 0.11),
    (6, 6, 1.34, 0, 0, 0.11),
    (7, 12, 1.4, 0, 0.022, 0),
    (13, 60, 1.5, 0.008, 0.040, 0),
    (61, 190, 1.6, 0.040, 0.120, 0),
    (191, 323, 1.6, 0.065, 0.180, 0),
]


def row_11_table():
    """Sample inequality (4), and the logarithm comparison at every table degree."""
    smallest = 1.0
    for first, last, q, A, C, beta in ROWS:
        alpha = q - 8 * A - 2 * C
        for cap in range(first, last + 1):
            t = sqrt(cap)
            assert alpha * cap + 0.828 * t + beta - alpha - 4 * t * log(t) > 1e-6
            if cap > 40 and cap not in (first, last):
                continue
            for d in range(1, cap + 1):
                sigma = 0 if beta == 0 else 0.11 if d <= 3 else 0.15
                tau = (2 * sqrt(d) - d / t - q - min(2, d) * sigma) / min(4, d)
                assert tau >= -1e-12
                for e, w2, near in ((1, sqrt(2), 0), (2, 2, 0), (2, 1 + sqrt(2), 1)):
                    for x in range(e + 1, cap + 1):
                        loss = w2 / (sqrt(x) * (sqrt(x) + sqrt(e)))
                        gain = 2 * (t / sqrt(x) - 1) / sqrt(d) + 1 / t - t * loss
                        price = (C if near else A) * max(1, (d - 3) / (x - e))
                        smallest = min(smallest, tau + gain + near * sigma + price)
    assert smallest > 1e-6
    print(f"Row 11: numerical sample of the finite table, smallest margin {smallest:.5f}.")
    print("  Lean checks the whole table exactly.")


if __name__ == "__main__":
    small_graphs()
    row_10()
    scalar_polynomials()
    row_11_table()
