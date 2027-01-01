"""Check the limiting ratio by disjoint calculations and test its exact maximizer."""

from fractions import Fraction as F
from math import factorial


def series(term, last):
    # Beyond this index the successive ratios of these positive terms are < 1/2.
    low = sum(term(i) for i in range(last + 1))
    return low, low + 2 * term(last + 1)


def bessel(k):
    return series(lambda j: F(1, factorial(j) * factorial(j + k)), 80)


def alpha():
    e_lo, e_hi = series(lambda j: F(2**j, factorial(j)), 125)
    a, b = bessel(0)
    c, d = bessel(1)
    return (e_lo - b) / (2 * (b + d)), (e_hi - a) / (2 * (a + c))


def costs(count):
    a, p = [1, 1], [0, 0]
    for i in range(1, count):
        a.append(i * a[-1] + a[-2])
        p.append(i * p[-1] + p[-2] + 1)
    return a, p


def check(limit=8):
    lo, hi = alpha()
    a, p = costs(72)
    assert a[10] == 1257686 and p[10] == 830199
    for i in range(1, len(a)):
        x = F(p[i], a[i])
        assert x < lo < hi < x + F(1, i * a[i])
    scale = 10**90
    digits = int(lo * scale)
    assert digits == int(hi * scale) == int(x * scale) == int((x + F(1, i * a[i])) * scale)
    print("Both exact intervals give 0." + str(digits))

    # Build the entire cost table by a literal greedy decomposition. Compare
    # integer scores using both endpoints of the Bessel interval. Since every
    # pairwise difference is affine, this certifies the true maximizer too.
    upto = a[limit + 1]
    lengths = [0] * upto
    for n in range(1, upto):
        i = 1
        while a[i + 1] <= n:
            i += 1
        lengths[n] = lengths[n - a[i]] + p[i]
    for r in range(1, limit + 1):
        target = 1 + sum((i - 1) * a[i] for i in range(2, r + 1))
        assert target == a[r + 1] - 1 - sum(a[1:r])
        for endpoint in (lo, hi):
            u, v = endpoint.as_integer_ratio()
            record = u * target - v * lengths[target]
            assert 0 < record < r * v
            assert all(0 <= u * n - v * lengths[n] < record
                       for n in range(a[r + 1]) if n != target)
    print("Unique worst case on every prefix through", upto - 1, "checked.")


if __name__ == "__main__":
    check()
