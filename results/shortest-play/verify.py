"""Regenerate the game by legal moves alone, then test the arithmetic results."""
from functools import cache
from itertools import combinations, combinations_with_replacement as boards


def check(p, x):
    if not p:
        raise AssertionError(x)


def children(x):
    for size in ((1, 2) if len(x) == 6 else (2,)):
        for take in combinations(range(len(x)), size):
            if not x[take[0]]:
                continue
            y = list(x)
            for i in take:
                y[i] -= 1
            yield tuple(sorted(y))


@cache
def length(x):
    values = [length(y) for y in set(children(x))]
    even = [v for v in values if v % 2 == 0]
    if even:
        return min(even) + 1
    return max(values, default=-1) + 1


def tight(x):
    a, b, c, d, e, f = x
    return ((a == 0 and b == c and d == e and b + d <= f and (b + d + f) % 2 == 0)
            or (a == d == 1 and e == 2 and f % 2 == 1))


def near(x):
    a, b, c, d, e, f = x
    return ((a == 1 and c == b + 1 and e == d + 1 and b + d + 2 <= f
             and (b + d + f) % 2 == 0)
            or (a == c == 1 and d == f)
            or x == (1, 1, 2, 2, 3, 3))


def total(x):
    return sum(x) + x[-1]


def fast_moves(x):
    low = total(x) // 2
    if low % 2 == 0:
        return set()
    return {y for y in children(x)
            if (tight(y) and total(y) + 2 == 2 * low)
            or (near(y) and total(y) + 3 == 2 * low)}


def pairs(table):
    return {x: z for keys, z in table for x in keys.split()}


def response(x, key):
    a, b, c, d, e, f = x
    if tight(x):
        if a:
            return "1235" if key == "12" else "156"
        if key == "6":
            return "23" + key if b else "456" if d else "66"
        p = "23" if ("2" in key or "3" in key) else ""
        q = "45" if ("4" in key or "5" in key) else ""
        return p + q + ("" if p and q else "6")
    if near(x):
        if x == (1, 1, 2, 2, 3, 3):
            return "1256" if key in ("12", "56") else "345" if key == "34" else "135"
        if c == 1:
            return "123" if set(key) <= set("123") else "145"
        return pairs([("1 3 5 13 15 35", "135"), ("12 16 25 56", "1256"),
                      ("14 34 36 46", "1346"), ("2 23 26", "236"),
                      ("4 45", "456"), ("24", "2345"),
                      ("6", "236" if b > 1 else "456" if d > c else "66")])[key]
    return pairs([("2 23 26", "236"), ("3", "33"), ("4 45 46", "456"),
                  ("5", "55"), ("6", "236" if b else "66"), ("24 25", "2345"),
                  ("34", "3344"), ("36", "236" if b else "3366"), ("56", "5566")])[key]


def check_table(x):
    a, b, c, d, e, f = x
    wide = (a == 0 and c % 2 == b % 2 and e % 2 == d % 2 and c-b+e-d == 2
            and b + e <= f and (b+e+f) % 2 == 0)
    if not (tight(x) or near(x) or wide):
        return 0
    ceiling = c + e + f if wide else (total(x) + 1) // 2
    check(length(x) <= ceiling and length(x) % 2 == 0, x)
    n = 0
    for y in set(children(x)):
        key = "".join(str(i + 1) for i in range(6) if x[i] != y[i])
        plan = response(x, key)
        z = tuple(u - plan.count(str(i+1)) for i, u in enumerate(x))
        check(z in set(children(y)) and length(z) % 2 == 0 and length(z) + 2 <= ceiling,
              (x, y, z, key, plan))
        n += 1
    return n


def main():
    replies = 0
    six = equal = second = lower = moves = 0
    for x in boards(range(15), 6):
        six += 1
        replies += check_table(x)
        t = total(x)
        d = length(x)
        check(t <= 2 * d + d % 2, x)
        check(tight(x) == (d % 2 == 0 and 2 * d == t), x)
        check(near(x) == (d % 2 == 0 and 2 * d == t + 1), x)
        winners = fast_moves(x)
        check((tight(x) or bool(winners)) == (d == t // 2), x)
        if d == t // 2 and d % 2:
            check(winners == {y for y in children(x) if length(y) == d - 1}, x)
        equal += tight(x)
        second += near(x)
        lower += d == t // 2
        moves += len(winners)
    print(f"{six:,} six-pile boards. {equal} tight, {second} one above, "
          f"{lower} at the floor, {moves} optimal sorted moves from winning floor cases.")
    print(f"{replies:,} replies from the proof tables checked.")
    seven = 0
    for x in boards(range(12), 7):
        seven += 1
        n, r, d = sum(x), length(x), length(x[:6])
        if n % 2:
            check(r == min(n // 2, d), x)
        elif 2 * d <= n:
            check(r == d, x)
        else:
            check(r in (n // 2 - 1, n // 2), x)
        check((r == d) == (2 * d <= n), x)
    print(f"{seven:,} seven-pile boards checked directly.")
    for x in ((1, 1, 1, 1, 2, 11), (1, 1, 2, 2, 3, 3),
              (1, 1, 2, 3, 4, 4), (0, 3, 3, 5, 5, 8)):
        print(x, "length", length(x), "T", total(x))
    print("Classification verified.")


if __name__ == "__main__":
    main()
