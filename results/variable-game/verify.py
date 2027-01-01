"""Exact endpoint algorithm and independent game-tree checks.

Python boxes are zero-based. c(i) denotes the coefficient in box i.
"""

from collections import Counter
from functools import cache
from itertools import product
from random import Random


def trim(x):
    while x and not x[-1]:
        x.pop()
    return tuple(x)


def moves(x, c):
    for i, count in enumerate(x):
        if count > c(i):
            y = [*x, 0]
            y[i] -= c(i) + 1
            y[i + 1] += 1
            if i:
                y[i - 1] += c(i - 1) - 1
                y[max(i - 2, 0)] += 1
            yield ("S", i), trim(y)
        if i and count >= c(i) and x[i - 1]:
            y = [*x, 0]
            y[i] -= c(i)
            y[i - 1] -= 1
            y[i + 1] += 1
            yield ("C", i), trim(y)


def literal(c):
    @cache
    def solve(x):
        # Mask bit k records reachability of a terminal board in k turns.
        mask, best, terminal = 0, (), None
        for move, y in moves(x, c):
            lengths, labels, end = solve(y)
            assert terminal is None or terminal == end
            terminal = end
            mask |= lengths << 1
            if len(labels) + 1 >= len(best):
                labels = tuple(sorted((*labels, move)))
                assert len(labels) > len(best) or labels == best
                best = labels
        if not mask:
            return 1, (), x
        # Bridging one bit to the left must fill the interval.
        covered = mask | (mask << 1)
        assert covered == (1 << covered.bit_length()) - (covered & -covered)
        return mask, best, terminal

    return solve


def endpoints(n, c):
    """Compute the extrema for n units in linear time in the number of digits.

    Returns minimum, maximum, lazy digits, terminal digits, and all counts
    of combines above the unit box in a longest play.
    """
    if n == 0:
        return 0, 0, (), (), {}
    assert n >= 1 and c(0) >= 1
    a, p, w, capacity = [1], [0], [4], [0]
    while True:
        i = len(a) - 1
        b = c(i)
        assert b >= 1
        capacity.append(capacity[-1] + b * a[i])
        if capacity[-1] >= n:
            break
        j = max(0, i - 1)
        a.append(b * a[i] + a[j])
        p.append(b * p[i] + p[j] + 1)
        w.append(b * w[i] + w[j] - (i + 1))

    rem = n
    x = [0] * len(a)
    for i in reversed(range(len(a))):
        x[i] = max(0, (rem - capacity[i] + a[i] - 1) // a[i])
        assert x[i] <= c(i)
        rem -= x[i] * a[i]
    assert rem == 0
    lazy = tuple(x)
    longest = 4 * n - sum(d * t for d, t in zip(x, w))

    # Each round has the net effect of one combine at its upper endpoint.
    # Visit the last, third-to-last, etc. full boxes of the run.
    counts = {}
    x.append(0)
    i = 1
    while i < len(x) - 1:
        if not x[i - 1] or x[i] < c(i):
            i += 1
            continue
        end = i
        while end + 1 < len(x) - 1 and x[end + 1] == c(end + 1):
            end += 1
        q = (end - i) // 2 + 1
        counts[i] = q
        longest += q * (end - i + 2 - q)
        for t in range(end, i - 1, -2):
            assert x[t] == c(t) and x[t - 1] > 0 and x[t + 1] < c(t + 1)
            x[t] = 0
            x[t - 1] -= 1
            x[t + 1] += 1
        i = end + 1

    top = len(a) - 1
    prev = max(0, top - 1)
    a.append(c(top) * a[top] + a[prev])
    p.append(c(top) * p[top] + p[prev] + 1)
    w.append(c(top) * w[top] + w[prev] - (top + 1))
    assert sum(d * v for d, v in zip(x, a)) == n
    assert all(0 <= d <= c(i) and not (i and d == c(i) and x[i-1]) for i, d in enumerate(x))
    shortest = sum(d * v for d, v in zip(x, p))
    assert longest == 4*n - sum(d * v for d, v in zip(x, w)) - sum(i*q for i, q in counts.items())
    return shortest, longest, lazy, trim(x), counts


def compare(n, c, solve):
    small, large, lazy, final, counts = endpoints(n, c)
    mask, labels, y = solve((n,) if n else ())
    assert mask == (1 << (large + 1)) - (1 << small), (n, small, large)
    assert final == y and len(labels) == large
    assert Counter(i for label, i in labels if label == "C") == counts
    x = (n,) if n else ()
    while True:
        z = next((z for (m, _), z in moves(x, c) if m == "S"), None)
        if z is None:
            break
        x = z
    assert x == lazy


def linear(i):
    return i + 1


def main():
    total = 0
    for period in product(range(1, 4), repeat=4):
        def c(i):
            return period[i % len(period)]
        solve = literal(c)
        for n in range(37):
            compare(n, c, solve)
        for digits in product(range(3), repeat=4):
            solve(trim(list(digits)))
        total += solve.cache_info().currsize
        solve.cache_clear()
    solve = literal(linear)
    assert solve((0, 3, 3))[0] == 0b1010
    for n in range(151):
        compare(n, linear, solve)
    total += solve.cache_info().currsize
    print("Literal game states checked", total)
    a = [1, 1]
    for i in range(1, 81):
        a.append(i * a[-1] + a[-2])
        witness = a[-1] - 1 - sum(a[1:i])
        _, high, lazy, final, counts = endpoints(witness, linear)
        assert witness - high == 1 + i*(i-1)//2
        assert lazy == final == (1, *range(1, i)) and not counts
    for r in range(1, 8):
        gaps = [n - endpoints(n, linear)[1] for n in range(a[r], a[r+1])]
        assert max(gaps) == 1 + r*(r-1)//2
    rng = Random(5493)
    for _ in range(150):
        data = [rng.randint(1, 15) for _ in range(7)]
        endpoints(rng.getrandbits(500), lambda i: data[i % 7])
    print("Sharp deficit checked on complete intervals through", a[8] - 1)
    print("For 10**100 units, minimum and maximum", *endpoints(10**100, linear)[:2])


if __name__ == "__main__":
    main()
