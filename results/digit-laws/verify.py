"""Compare direct expansions to exact polynomial and gap formulas."""

from collections import Counter
from fractions import Fraction as F
from math import factorial


def terms(n):
    a = [1, 1]
    for i in range(1, n+1):
        a.append(i * a[-1] + a[-2])
    return a


def suffixes(n):
    r = [0] * (n + 2)
    r[n], r[n+1] = 1, -1
    for j in range(n-1, -1, -1):
        r[j] = (j+1)*r[j+1] + r[j+2]
    return r


def gap_table(n, a, r):
    return {(i, j): (a[i+1] - a[i]) * (j - (j == i+1)) * r[j]
            for j in range(2, n+1) for i in range(1, j)}


def joint(n):
    """(sum of digits, number of empty positions) on the top interval."""
    old, cur = {(0, 0): 1}, {(0, 1): 1, (1, 0): 1}
    for j in range(2, n+1):
        new = Counter()
        for (s, z), count in cur.items():
            for d in range(j):
                new[s+d, z+(d == 0)] += count
        for (s, z), count in old.items():
            new[s+j, z+1] += count
        old, cur = cur, new
    return Counter(cur) - Counter({(s, z+1): v for (s, z), v in old.items()})


def literal(n, a):
    hist, pairs, blanks = Counter(), Counter(), Counter()
    for x in range(a[n], a[n+1]):
        s = z = 0
        last = None
        for i in reversed(range(1, n+1)):
            d, x = divmod(x, a[i])
            if d:
                s += d
                if last:
                    pairs[i, last] += 1
                last = i
            else:
                z += 1
                blanks[i] += 1
        hist[s, z] += 1
    return hist, pairs, blanks


def check(n, a):
    r = suffixes(n)
    width = a[n+1] - a[n]
    assert r[0] + r[1] == width
    gaps = gap_table(n, a, r)
    blank = {i: a[i]*(r[i]+r[i+1]) for i in range(1, n+1)}
    if n <= 8:
        hist, pairs, blanks = literal(n, a)
        assert hist == joint(n)
        assert pairs == Counter(gaps)
        assert blanks == Counter(blank)
        assert sum(hist.values()) == width
    assert sum(gaps.values()) == (n-1)*width - sum(blank.values())
    if n >= 2:
        long_gaps = sum(v for (i, j), v in gaps.items() if j-i >= 3)
        assert 3*long_gaps == width - 3*a[n] + (n+2)*a[n-2] - a[n-1]
        assert 0 < (n-1)*(width-3*long_gaps) <= 3*width
        assert long_gaps == sum((a[i+1]-a[i])*(r[i+2]+r[i+3]) for i in range(1, n-1))
        return F(long_gaps, width)


def bessel(h):
    """Strict lower and upper bounds for I_h(2)."""
    part = sum(F(1, factorial(j)*factorial(j+h)) for j in range(32))
    return part, part + F(2, factorial(32)*factorial(32+h))


def tail(k):
    """Rigorous enclosure for the limiting expected count at lengths >= k."""
    b, B = bessel(k)
    c, C = bessel(k+1)
    d, D = bessel(0)
    e, E = bessel(1)
    return tuple(((k*k+2*k+2)*x+(k+2)*y) / (k*(k-2)*z)
                 for x, y, z in [(b, c, D+E), (B, C, d+e)])


def main():
    a = terms(300)
    for n in [*range(1, 26), 50, 100, 200, 300]:
        last = check(n, a)
    print("All joint histograms and individual gap counts through", a[9]-1, "agree.")
    print("Mean long gaps at n=300", float(last))
    assert tail(3)[0] < F(1, 3) < tail(3)[1]
    r = suffixes(300)
    counts = gap_table(300, a, r)
    for k in range(3, 12):
        low, high = tail(k)
        assert int(10**17*low) == int(10**17*high)
        # Independent finite totals for the tail, at n=300.
        actual = F(sum(v for (i, j), v in counts.items() if j-i >= k), a[301]-a[300])
        assert 0 < low - actual < F(2, 299**(k-2))
        print(f"Tail from {k}, first 17 decimal places   0.{int(10**17*low):017}")


if __name__ == "__main__":
    main()
