"""Literal game DAG, direct long-play formula, and small exhaustive checks."""

from collections import Counter
from functools import cache
from itertools import product
from random import Random


def trim(x):
    while x and not x[-1]:
        x.pop()
    return tuple(x)


def moves(x, c, k):
    """All legal moves, using the three input rules of Definition 1.7."""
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


def literal(c, k):
    @cache
    def solve(x):
        best = [()]
        for m, y in moves(x, c, k):
            seq = tuple(sorted((*solve(y), m)))
            if len(seq) > len(best[0]):
                best = [seq]
            elif len(seq) == len(best[0]):
                best.append(seq)
        assert all(seq == best[0] for seq in best), (x, c, k, best)
        return best[0]

    @cache
    def lazy(x):
        answers = set()
        for (label, i), y in moves(x, c, k):
            if label == "S":
                tail, z = lazy(y)
                answers.add((tuple(sorted((*tail, i))), z))
        assert len(answers) <= 1
        return answers.pop() if answers else ((), x)

    return solve, lazy


def direct(n, c, k):
    """Compute the lazy board, split counts, combining counts and length.

    Index zero is the unit box. S[0] represents the first combine as well.
    All three dictionaries omit zero counts.
    """
    w, cap = [1], [0, c]
    while cap[-1] < n:
        i = len(w)
        w.append(cap[i] + 1 if i <= k else cap[i] - cap[i-k-1])
        cap.append(cap[i] + c*w[i])
    left = n
    a = [0]*len(w)
    for i in reversed(range(len(w))):
        a[i] = max(0, (left - cap[i] + w[i] - 1)//w[i])
        left -= a[i]*w[i]
        assert 0 <= a[i] <= c and 0 <= left <= cap[i]
    lazy = trim(a.copy())
    split = Counter()
    for u in reversed(range(1, len(a))):
        num = a[u] + (c+1)*split[u] - c*split[u+k+1]
        assert num >= 0
        if num:
            split[u-1] = num
    assert n + split[k] + c*split[k+1] == a[0] + (c+1)*split[0]
    length = split.total()
    combine = Counter()
    i = 0
    a.append(0)
    while i < len(a):
        if a[i] != c:
            i += 1
            continue
        start = i
        while i < len(a) and a[i] == c:
            i += 1
        size = i - start
        q = size//(k+1)
        if q:
            combine[start+k] += q
            length += q*(size+1) - (k+1)*q*(q+1)//2
            a[i] += 1
    return lazy, split, combine, length


def policy(board, c, k):
    counts = Counter()
    first = None
    while True:
        opts = dict(moves(board, c, k))
        if not opts:
            return (board if first is None else first), counts
        kind, i = max(opts, key=lambda m: (m[0] == "S", -m[1]))
        if kind == "C" and first is None:
            first = board
        counts[kind, i] += 1
        board = opts[kind, i]


def check(n, c, k, solve, lazy):
    x = (n,) if n else ()
    y, s, m, total = direct(n, c, k)
    seq = solve(x)
    splits, board = lazy(x)
    assert board == y and s == Counter(splits)
    assert len(seq) == total
    assert m == Counter(i for kind, i in seq if kind == "C")
    assert Counter(seq)["S", 0] == s[0]
    assert policy(x, c, k) == (board, Counter(seq))


def example():
    x = (15,)
    board, s, m, length = direct(15, 1, 1)
    assert (board, s.total(), m, length) == ((0, 1, 0, 1, 1), 22, {4: 1}, 23)
    prefix = [0]*7 + [1, 0, 1, 1, 0, 1, 2, 0, 1, 2, 0, 3, 1, 2]
    for i in prefix:
        x = dict(moves(x, 1, 1))["S", i]
        assert x != board
    assert x == (2, 0, 0, 1, 1)
    assert dict(moves(x, 1, 1))["S", 0] == board
    y = dict(moves(x, 1, 1))["C", 4]
    z = dict(moves(y, 1, 1))["S", 0]
    assert y != board and z != board
    assert z == dict(moves(board, 1, 1))["C", 4]
    assert len(prefix) + 2 == length
    assert not list(moves(z, 1, 1))


def check_blocks(c, k):
    # Independent literal simulation of phase two, including long carry chains.
    rng = Random(100*c + k)
    examples = [[c]*t for t in range(1, 26)]
    for _ in range(24):
        row = []
        for _ in range(5):
            row.extend([c]*rng.randrange(1, 2*k+4))
            row.append(rng.choice([0, c-1]))
        examples.append(row)
    for row in examples:
        w = [1]
        while len(w) < len(row):
            w.append(c*sum(w[-k-1:]) + int(len(w) <= k))
        n = sum(a*b for a, b in zip(w, row))
        x, s, counts, total = direct(n, c, k)
        # Check the formula against an independent phase-two simulation.
        _, simulated = policy(x, c, k)
        assert total == s.total() + simulated.total()
        assert counts == Counter({u: v for (kind, u), v in simulated.items() if kind == "C"})
        assert not simulated["S", 0]
    return len(examples)


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    games = positions = lazy_positions = blocks = general = 0
    for c, k in product(range(1, 5), range(1, 6)):
        solve, lazy = literal(c, k)
        for n in range(45):
            check(n, c, k, solve, lazy)
            games += 1
        for digits in product(range(4), repeat=4):
            x = trim(list(digits))
            seq = solve(x)
            board, count = policy(x, c, k)
            assert count == Counter(seq) and lazy(x)[1] == board
            general += 1
        positions += solve.cache_info().currsize
        lazy_positions += lazy.cache_info().currsize
        blocks += check_blocks(c, k)
    example()
    big = direct(10**9, 1, 2)
    assert big[3] == 1419643162 and big[2] == {7: 1, 13: 1, 19: 1, 29: 1}
    print(games, "unit starts and", general, "four-box inputs")
    print(positions, "game states and", lazy_positions, "split-only states")
    print(blocks, "larger block checks, n=15 witness and billion-coin example passed")


if __name__ == "__main__":
    main()
