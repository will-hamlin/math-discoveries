"""Verify the sharp puzzle and finite-test examples without Lean dependencies."""

from itertools import chain, combinations, product


def require(ok, data):
    if not ok:
        raise ValueError(data)


def box(weights, n):
    return product(*(range(n*w+1) for w in weights))


def height(weights, x):
    return min(a//b for a, b in zip(x, weights))


def solve(weights, rules, n):
    """Compute mex by direct legal moves. The formula is not used."""
    table = {}
    for x in box(weights, n):
        opts = set()
        for u in rules:
            y = tuple(i-j for i, j in zip(x, u))
            if y in table:
                opts.add(table[y])
        value = 0
        while value in opts:
            value += 1
        table[x] = value
    return table


def subsets(items):
    return chain.from_iterable(combinations(items, i) for i in range(len(items)+1))


def finite():
    sets = tests = certified = boards = 0
    for w, cap, axes in (((1, 1), 2, True), ((1, 1), 3, False),
                         ((1, 2), 2, False), ((1, 1, 1), 1, True)):
        candidates = [x for x in box(w, cap) if any(x) and (axes or all(x))]
        small = [(x, height(w, x)) for x in box(w, cap+1)]
        for rules in subsets(candidates):
            sets += 1
            data = solve(w, rules, cap+1)
            for d in range(1, cap+4):
                tests += 1
                if all((data[x] == 0) == (h % d == 0) for x, h in small):
                    certified += 1
                    require(d <= cap+1, (w, rules, d))
                    wide = solve(w, rules, 3*cap+4)
                    for x, v in wide.items():
                        require(v == height(w, x) % d, (w, rules, x, v, d))
                    boards += len(wide)
    print(f"Verified {tests:,} tests on {sets:,} rulesets. "
          f"{certified:,} passes checked on {boards:,} expanded boards.")


def sharp():
    boards = 0
    for k in range(2, 41):
        rules = [(j, j) for j in range(1, k)]+[(k, k-1)]
        data = solve((1, 1), rules, k+1)
        for i, j in box((1, 1), k):
            require(data[i, j] == min(i, j), (k, i, j))
            boards += 1
        require(data[k+1, k] == 0 and data[k, k+1] != 0, (k, data[k+1, k]))
        require((min(k+1, k) % (k+1)) != 0, k)
        if k == 10:
            losses = [x for x, v in data.items() if v == 0 and min(x) > 0]
            require((11, 10) in losses, losses)
            moves = [(a, b) for a, b in rules if data[10-a, 11-b] == 0]
            require(moves == [(10, 9)], moves)
    print(f"Verified the sharpness family for 39 caps on {boards:,} small boards and both swaps.")


if __name__ == "__main__":
    sharp()
    finite()
