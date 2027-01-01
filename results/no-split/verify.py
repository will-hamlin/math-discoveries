"""Exhaust the response tree against both choices of seat, then check minimax."""

from functools import cache


def terms(k):
    a, p = [1, 1], [0, 0]
    while len(a) <= k:
        i = len(a)-1
        a.append(i*a[i] + a[i-1])
        p.append(1 + i*p[i] + p[i-1])
    return a, p


def combines(x):
    # x[0] is unused. The extra top box is always empty in nonterminal play.
    if x[1] >= 2:
        y = list(x)
        y[1] -= 2
        y[2] += 1
        yield 1, tuple(y)
    for i in range(2, len(x)-1):
        if x[i] >= i and x[i-1]:
            y = list(x)
            y[i] -= i
            y[i-1] -= 1
            y[i+1] += 1
            yield i, tuple(y)


def splits(x):
    for i in range(2, len(x)-1):
        if x[i] > i:
            y = list(x)
            y[i] -= i+1
            y[i+1] += 1
            if i == 2:
                y[1] += 1
            else:
                y[i-1] += i-2
                y[i-2] += 1
            yield i, tuple(y)


def priority(move):
    i, _ = move
    return (i == 1, {3: 0, 2: 1}.get(i, i))


def start(n, k):
    return (0, n) + (0,)*k


def check_tree(n, k, target, seat):
    todo = [(start(n, k), seat, 0)]
    seen = {}
    leaves = 0
    while todo:
        x, turn, depth = todo.pop()
        state = x, turn
        if state in seen:
            assert depth == seen[state]
            continue
        seen[state] = depth
        opts = list(combines(x))
        assert x[2] <= 2+turn
        assert all(x[j] <= j for j in range(3, len(x)))
        for j, _ in opts:
            if j >= 3:
                assert sum(x[2:j]) <= j-2+turn
        if not turn or not opts:
            assert not list(splits(x))
        if not opts:
            assert sum(x) == x[k] == 1 and depth == target
            leaves += 1
            continue
        choices = [min(opts, key=priority)] if turn else opts
        todo.extend((y, not turn, depth+1) for _, y in choices)
    assert leaves
    return len(seen)


@cache
def win(x):
    opts = [*combines(x), *splits(x)]
    return any(not win(y) for _, y in opts)


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    a, price = terms(160)
    for k in range(1, len(a)):
        assert bool(price[k] % 2) == (k % 8 in (2, 3, 4, 7))
    total = 0
    for k in range(1, 10):
        n = a[k]
        visits = [check_tree(n, k, price[k], turn) for turn in (True, False)]
        total += sum(visits)
        print(k, n, price[k], visits, flush=True)
        if k <= 6:
            assert win(start(n, k)) == bool(price[k] % 2)
            win.cache_clear()
    # Outside the theorem's hypothesis the policy can run out of units.
    x = start(6, 3)
    for _ in range(3):
        x = dict(combines(x))[1]
    assert not list(combines(x)) and list(dict(splits(x))) == [2]
    print(total, "visited states across both seats and all term starts through a_9")
    print("Minimax through a_6, parity through a_160 and the 6-unit boundary passed")


if __name__ == "__main__":
    main()
