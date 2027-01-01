"""Independent normal-play check of the delayed-period examples. No dependencies."""

from itertools import combinations, product
from math import gcd


def require(ok, data):
    if not ok:
        raise ValueError(data)


def table(rules, width, height):
    # No period or height formula enters this recurrence. A board wins
    # precisely when one of the legal moves leaves a losing board.
    win = [bytearray(height + 1) for _ in range(width + 1)]
    for x, row in enumerate(win):
        for y in range(height + 1):
            for a, b in rules:
                if x >= a and y >= b and not win[x-a][y-b]:
                    row[y] = 1
                    break
    return win


def example_rules(k):
    core = tuple((j, 2*j) for j in range(1, k+1))
    extra = sorted(set(product(range(1, k+1), range(2, 2*k+1))) - set(core))
    if k <= 2:
        for count in range(len(extra)+1):
            for choices in combinations(extra, count):
                yield core + choices
    else:
        yield core
        yield core + tuple(extra[::2])
        yield core + tuple(extra)


def onset(m, k):
    r = m % (k+1)
    if not r:
        return max(0, m-k)
    if r == 1:
        return m-1
    return m-r+1


def verify():
    # The prior-work note uses Chakrawar's T(2,5) shifts. Only the two
    # starting outcomes are needed here. Compute both from the moves alone.
    prior = table(((2, 5), (5, 2), (7, 7)), 56, 61)
    require((prior[0][5], prior[56][61]) == (0, 1), "T(2,5) witness")

    families = boards = diagonals = periods = lines = 0
    for k in range(1, 7):
        d = k+1
        for rules in example_rules(k):
            families += 1
            data = table(rules, 152, 228)
            for x, row in enumerate(data):
                for y, value in enumerate(row):
                    require(value == (min(x, y//2) % d != 0), (rules, x, y))
                boards += len(row)
            for m in range(73):
                seq = [row[x+m] for x, row in enumerate(data)]
                if rules == ((1, 2),) and m == 8:
                    require("".join("LW"[i] for i in seq[:16]) == "LWLWLWLWLLWWLLWW", seq)
                # Last mismatch plus one, computed separately for every candidate.
                # Every comparison reaches more than a full cycle past the bend.
                for t in range(1, 6*d+1):
                    start = max((x+1 for x in range(len(seq)-t) if seq[x] != seq[x+t]), default=0)
                    expected = onset(m, k)
                    if t % (2*d) == 0:
                        require(start == expected, (rules, m, t, start, expected))
                    else:
                        require(start > m, (rules, m, t, start))
                    periods += 1
                diagonals += 1
            # Rational lines through consecutive lattice points, including
            # intercepts of either sign. Skip repeats of the same line.
            for p, q in product(range(1, 7), repeat=2):
                if gcd(p, q) != 1:
                    continue
                for h in range(-9, 10):
                    a, b = max(-h, 0), max(h, 0)
                    pairs = 0
                    for x in range(a+b, len(data)-2*d*q):
                        y, r = divmod(p*x+h, q)
                        if r == 0 and 0 <= y < len(data[x])-2*d*p:
                            require(data[x][y] == data[x+2*d*q][y+2*d*p], (rules, p, q, h, x))
                            pairs += 1
                    require(pairs > 0, (k, p, q, h))
                    lines += 1
    m = 1_000_000
    # Count remaining turns independently by simulating just the four
    # boards straddling the million-counter boundary.
    for x in (m-2, m-1, m+2, m+3):
        a, b, count = x, x+m, 0
        while a and b >= 2:
            a -= 1
            b -= 2
            count += 1
        require(count % 2 == (x != m-2), (x, count))
    print(f"Verified {families:,} rulesets, {boards:,} boards, {lines:,} rational lines, "
          f"{diagonals:,} diagonals and {periods:,} candidate periods. Million-counter example passed.")


if __name__ == "__main__":
    verify()
