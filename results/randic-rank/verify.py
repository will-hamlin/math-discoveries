"""Check the four counterexamples and test the corrected bounds on small graphs.

Large graphs are stored as independent classes of vertices with identical
neighbors. Any vector summing to zero on a class is an eigenvector of the
adjacency matrix with value 0, and of the Laplacian with value the degree.
All other eigenvalues come from the small matrix indexed by the classes.
Every comparison uses integers or rational bounds.
"""

from fractions import Fraction as Q
from itertools import combinations
from math import isqrt

N = 10**15


def low(x):
    x = Q(x)
    return Q(isqrt(x.numerator * N * N // x.denominator), N)


def rank(matrix):
    a = [[Q(x) for x in row] for row in matrix]
    done = 0
    for col in range(len(a)):
        pivot = next((i for i in range(done, len(a)) if a[i][col]), None)
        if pivot is None:
            continue
        a[done], a[pivot] = a[pivot], a[done]
        for i in range(done + 1, len(a)):
            f = a[i][col] / a[done][col]
            if f:
                a[i] = [x - f * y for x, y in zip(a[i], a[done])]
        done += 1
    return done


def positive(matrix):
    """Exact test that a symmetric rational matrix is positive definite."""
    a = [[Q(x) for x in row] for row in matrix]
    n = len(a)
    for i in range(n):
        if a[i][i] <= 0:
            return False
        for j in range(i + 1, n):
            f = a[j][i] / a[i][i]
            if f:
                for k in range(i, n):
                    a[j][k] -= f * a[i][k]
    return True


class Classes:
    def __init__(self):
        self.size = []
        self.joined = set()

    def add(self, size, *others):
        self.size.append(size)
        me = len(self.size) - 1
        self.joined |= {frozenset((me, x)) for x in others}
        return me

    def finish(self):
        n = len(self.size)
        self.link = [[int(frozenset((i, j)) in self.joined) for j in range(n)] for i in range(n)]
        self.degree = [sum(x * s for x, s in zip(row, self.size)) for row in self.link]
        self.order = sum(self.size)
        self.rank = rank(self.link)  # repeated rows and columns do not change it
        self.index = sum(
            self.size[i] * self.size[j] * low(Q(1, self.degree[i] * self.degree[j]))
            for i, j in map(tuple, self.joined)
        )
        return self

    def below(self, t, laplacian):
        """Prove that the largest eigenvalue is less than t.

        Multiplying row i by size i makes the class matrix symmetric and keeps
        the sign of the quadratic form.
        """
        n, s = len(self.size), self.size
        sign = -1 if laplacian else 1
        form = [
            [
                (t - (self.degree[i] if laplacian else 0)) * s[i] * (i == j)
                - sign * self.link[i][j] * s[i] * s[j]
                for j in range(n)
            ]
            for i in range(n)
        ]
        inside = max(self.degree) if laplacian else 0
        return inside < t and positive(form)

    def diameter(self):
        far = 0
        for start in range(len(self.size)):
            seen = {start: 0}
            queue = [start]
            for i in queue:
                for j, x in enumerate(self.link[i]):
                    if x and j not in seen:
                        seen[j] = seen[i] + 1
                        queue.append(j)
            assert len(seen) == len(self.size), "connected"
            far = max(far, *seen.values())
        return max(far, 2 if max(self.size) > 1 else 0)


def chain(s, k, odd=False):
    g = Classes()
    blocks = []
    for _ in range(s):
        x = g.add(k)
        blocks.append((x, g.add(k, x)))
    links = [g.add(1, a[0], b[0]) for a, b in zip(blocks, blocks[1:])]
    if odd:
        g.add(1, *blocks[0], *links[:1])
    return g.finish()


def cone(s, k):
    g = Classes()
    sides = []
    for _ in range(s):
        x = g.add(k)
        sides += [x, g.add(k, x)]
    g.add(1, *sides)
    return g.finish()


def counterexamples():
    g = chain(3, 100)
    assert (g.order, g.rank) == (602, 6) and g.diameter() > 0
    assert g.below(222, True) and g.index > 298
    assert g.index > 6**2 + 222 and g.index > 2**6 + 222
    print(f"481680, 477903: order 602, rank 6, mu < 222, R > {float(g.index):.3f}")

    g = chain(16, 32)
    assert (g.order, g.rank) == (1039, 32) and g.diameter() > 0
    assert g.below(34, False) and g.index > 497
    # sqrt(2) < 10/7 and (32 + 34)^10 < 497^7
    assert 2 * 49 < 100 and 66**10 < 497**7
    print(f"501180: order 1039, rank 32, rho < 34, R > {float(g.index):.3f}")

    g = cone(8, 12)
    assert g.order == 193 and g.diameter() == 2
    t = Q(80, 2) - g.rank
    assert g.below(t, False) and g.index > 88
    print(f"2322190: order 193, rank {g.rank}, diameter 2, D(q + rho) < 80, R > {float(g.index):.3f}")


def families():
    count = 0
    for s in range(1, 6):
        for k in (1, 2, 3, 5, 10, 40):
            for odd in (False, True):
                g = chain(s, k, odd)
                assert g.rank == 2 * s + odd
                root = isqrt(4 * k)
                assert g.below(2 * k + 3 + root, True)  # 2k + 2 + 2 sqrt(k) is below this
                assert g.index > Q(s * k * k, k + 2)
                if not odd:
                    assert g.index > s * k - (s - 1) - Q(1, 10**9)
                count += 1
    print(f"Ranks and bounds checked for {count} members of the two families.")


def small_graphs(top=5):
    count = 0
    for n in range(2, top + 1):
        pairs = list(combinations(range(n), 2))
        for mask in range(1 << len(pairs)):
            g = Classes()
            g.size = [1] * n
            g.joined = {frozenset(e) for i, e in enumerate(pairs) if mask >> i & 1}
            reached = {0}
            for _ in range(n):
                reached |= {v for e in g.joined if e & reached for v in e}
            if len(reached) < n:
                continue
            g.finish()
            # Neither bound can fail by as much as 1/10^6.
            slack = Q(1, 10**6)
            t = 2 * g.index / (g.rank // 2) - slack
            assert not g.below(t, True)
            t = low(8 * g.index) - g.rank - slack
            assert t <= 0 or not g.below(t, False)
            count += 1
    print(f"Both corrected bounds hold on {count} labelled connected graphs, up to 1/10^6.")


if __name__ == "__main__":
    counterexamples()
    families()
    small_graphs()
