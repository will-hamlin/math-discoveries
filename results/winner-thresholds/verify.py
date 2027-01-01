"""Exhaustive normal-play winners versus the closed formula."""

from functools import cache


def trim(x):
    while x and not x[-1]:
        x.pop()
    return tuple(x)


def moves(x, c, k):
    """All legal moves, using the three input rules of the paper."""
    for i, a in enumerate(x):
        if a >= c + 1:
            y = [*x, 0]
            y[i] -= c + 1
            y[i+1] += 1
            if i == k:
                y[0] += 1
            elif i > k:
                y[i-k-1] += c
            yield ("S", i), trim(y)
        if i:
            low = max(0, i-k)
            if i < k and x[0] < c + 1:
                continue
            if min(x[low:i+1]) < c:
                continue
            y = [*x, 0]
            for u in range(low, i+1):
                y[u] -= c
            if i < k:
                y[0] -= 1
            y[i+1] += 1
            yield ("C", i), trim(y)



def threshold(c, k):
    b = c + 1
    return b**3 - (3*b - 1 if k == 1 else int(k == 2))


def winner(n, c, k):
    """Return the winning seat in the normal two-player game."""
    if n < 0 or min(c, k) < 1:
        raise ValueError("Expected n >= 0, c and k positive")
    b = c + 1
    d = b*b - int(k == 1)
    f = c*(d+b) + (0 if k == 1 else b - int(k == 2))
    q, u = divmod(n, d)
    parity = b if n >= f else q*b + u//b
    return 1 if parity % 2 else 2


def literal(c, k):
    @cache
    def first(x):
        return any(not first(y) for _, y in moves(x, c, k))
    return first


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    states = cases = 0
    for c in range(1, 7):
        for k in range(1, 6):
            brute = literal(c, k)
            b = c+1
            failures = []
            for n in range(b**3 + 3*b + 1):
                actual = 1 if brute((n,)) else 2
                assert actual == winner(n, c, k), (n, c, k)
                if actual != (2 if c % 2 else 1):
                    failures.append(n)
                cases += 1
            assert max(failures) + 1 == threshold(c, k)
            states += brute.cache_info().currsize
            brute.cache_clear()
    print(cases, "starts,", states, "states across 30 games.")
    print("Last exception and every earlier start verified.")
    print("Thresholds for c=2 and k=1,2,3", [threshold(2,k) for k in (1,2,3)])


if __name__ == "__main__":
    main()
