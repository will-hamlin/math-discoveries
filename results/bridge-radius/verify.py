"""Rebuild the graphs vertex by vertex and compare exact rational bounds."""

from fractions import Fraction as Q
from math import isqrt


def require(ok, message):
    if not ok:
        raise ValueError(message)


def bridge(k):
    """Two copies of K_k minus the edge ab, joined by an edge between the two a's."""
    a, b = 0, 1
    adj = [set() for _ in range(2 * k)]
    for half in (0, k):
        for x in range(k):
            for y in range(x):
                if (x, y) != (b, a):
                    adj[half + x].add(half + y)
                    adj[half + y].add(half + x)
    adj[a].add(k + a)
    adj[k + a].add(a)
    return adj


def eccentricities(adj):
    out = []
    for start in range(len(adj)):
        dist = {start: 0}
        queue = [start]
        for v in queue:
            for w in adj[v]:
                if w not in dist:
                    dist[w] = dist[v] + 1
                    queue.append(w)
        require(len(dist) == len(adj), "disconnected graph")
        out.append(max(dist.values()))
    return out


def root(q, scale=10**15):
    """Rational lower and upper bounds for the square root of q."""
    m = isqrt(scale * scale * q.numerator // q.denominator)
    return Q(m, scale), Q(m + 1, scale)


def log3(terms=20):
    """Bounds from log 3 = 2 artanh(1/2) with a geometric tail."""
    low = sum(Q(1, (2 * j + 1) * 4**j) for j in range(terms))
    return low, low + Q(4, 3 * (2 * terms + 1) * 4**terms)


def randic(adj):
    """Bounds for the sum over unordered edges, grouped by degree product."""
    count = {}
    for v, near in enumerate(adj):
        for w in near:
            if w < v:
                d = len(near) * len(adj[w])
                count[d] = count.get(d, 0) + 1
    bounds = [(c, *root(Q(1, d))) for d, c in count.items()]
    return sum(c * lo for c, lo, _ in bounds), sum(c * hi for c, _, hi in bounds)


def second_lower(adj):
    """Least Rayleigh quotient on the plane spanned by the two half vectors.

    The halves have equal norm and equal energy, so the minimum is
    (inner energy - |cross energy|) / norm. By min-max it bounds lambda_2 below.
    """
    k = len(adj) // 2
    weight = [27, 28] + [29] * (k - 2)
    x = weight + [0] * k
    y = [0] * k + weight

    def energy(u, v):
        return sum(u[i] * sum(v[j] for j in near) for i, near in enumerate(adj))

    norm = sum(t * t for t in weight)
    inner = energy(x, x)
    require(inner == energy(y, y), "asymmetric halves")
    return Q(inner - abs(energy(x, y)), norm)


def odd_polynomial(k, x):
    """Its only positive root is lambda_2. See PROOF.md."""
    return x * (x + 1) * (x - k + 3) - (2 * x + 1) * (k - 2)


def main():
    low3, high3 = log3()
    for k in range(3, 81):
        adj = bridge(k)
        ecc = eccentricities(adj)
        require((min(ecc), max(ecc)) == (3, 5), "wrong radius or diameter")
        lo, hi = randic(adj)
        require(lo <= k, "index above n/2")
        if k >= 29:
            value = second_lower(adj)
            require(value == k - Q(846 * k + 2063, 841 * k - 169), "wrong formula")
            require(value > hi - low3, f"no violation at k = {k}")
            require(odd_polynomial(k, hi - low3) < 0, "the two methods disagree")
        else:
            threshold = lo - high3
            require(threshold > 0 and odd_polynomial(k, threshold) > 0,
                    f"unexpected violation at k = {k}")
    print("Bridge graphs of order 6 through 160 checked. Radius 3 and diameter 5 throughout.")
    print("The bound first fails in this family at order 58 and fails at every larger order checked.")


if __name__ == "__main__":
    main()
