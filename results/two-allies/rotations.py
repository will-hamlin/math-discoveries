"""Second finite check. Represent allies by distance and rotate at each move."""

from functools import cache


def transitions(a, k):
    # Fixed width. Box eight is a sentinel above the largest input.
    for j in range(8):
        if a[j] >= 2:
            b = list(a)
            b[j] -= 2
            b[j+1] += 1
            if j >= k:
                b[max(0, j-k-1)] += 1
            assert b[8] == 0
            yield tuple(b)
        if j:
            b = list(a)
            for i in range(max(0, j-k), j+1):
                b[i] -= 1
            if j < k:
                b[0] -= 1
            if min(b) >= 0:
                b[j+1] += 1
                assert b[8] == 0
                yield tuple(b)


def sweep(p, k, stop):
    # One p-bit ring for each distance 1,...,floor(p/2).
    # Bit a in ring d represents the two small seats a and a+d (mod p).
    # Compute wins for the LARGE team, so the quantifiers reverse.
    rings = p//2
    full = (1 << (rings*p)) - 1
    first = sum(1 << (i*p) for i in range(rings))
    last = first << (p-1)
    now = first | sum(1 << (i*p + p-i-1) for i in range(rings))
    prev = last | sum(1 << (i*p + p-i-2) for i in range(rings))

    @cache
    def big(x):
        every, some = full, 0
        moved = False
        for y in transitions(x, k):
            moved = True
            v = big(y)
            parent = ((v & ~last) << 1) | ((v & last) >> (p-1))
            every &= parent
            some |= parent
        if not moved:
            return full ^ prev
        return (every & now) | (some & ~now)

    failures = [n for n in range(2, stop) if big((n,)+(0,)*8) != full]
    size = big.cache_info().currsize
    big.cache_clear()
    return 1 + max(failures), size


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    states = 0
    for k in range(1, 9):
        for p in range(6, 41):
            upper = {6: 38, 7: 32}.get(p, 22)
            answer, n = sweep(p, k, upper)
            expected = (13 if p == 6 else 8) if k == 1 else min(9+k, 12)
            assert answer == expected, (p, k, answer, expected)
            states += n
    print(states, "boards across 280 pairs of parameters. All cutoffs agree.")


if __name__ == "__main__":
    main()
