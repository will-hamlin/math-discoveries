"""Compute a winning policy, then independently check it and the outcome."""

from functools import cache
from typing import NamedTuple


class Answer(NamedTuple):
    digits: tuple
    minimum: int
    extra: bool
    winner: int
    forced_length: int


def solve(n):
    """Digits are in increasing order, with the unused index 0 included."""
    if n < 0:
        raise ValueError("Expected a nonnegative number of units")
    a, p = [1, 1], [0, 0]
    while a[-1] <= n:
        i = len(a)-1
        a.append(i*a[i] + a[i-1])
        p.append(i*p[i] + p[i-1] + 1)
    digits = [0]*max(5, len(a))
    for i in reversed(range(1, len(a))):
        digits[i], n = divmod(n, a[i])
    minimum = sum(u*v for u, v in zip(p, digits))
    j = next((i for i in range(2, len(digits)) if digits[i]), 0)
    extra = digits[1] == 1 and j % 4 == 1
    length = minimum + int(extra)
    return Answer(tuple(digits), minimum, extra, 1 if length % 2 else 2, length)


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


def moves(x):
    for i, y in combines(x):
        yield ("C", i), y
    for i, y in splits(x):
        yield ("S", i), y


def strategy(x, extra):
    """Applied on the predicted winner's turns against arbitrary replies."""
    options = dict(moves(x))
    if not options:
        return None
    if x[1] == 0 and x[2] == 3:
        return ("S", 2)
    if ("C", 3) in options:
        return ("C", 3)
    if extra and x[1] == 2 and x[2] == 2:
        return ("C", 1)
    if ("C", 2) in options:
        return ("C", 2)
    return min((m for m in options if m[0] == "C"), key=lambda m: (m[1] == 1, m[1]))


@cache
def minimax(x):
    return any(not minimax(y) for _, y in moves(x))


def check(n, full):
    answer = solve(n)
    start = (0, n) + (0,)*(len(answer.digits)-2)
    if full:
        assert minimax(start) == (answer.winner == 1), n
    todo = [(start, 0, 0)]
    seen = {}
    max_delay = 0
    while todo:
        x, turns, count = todo.pop()
        who = turns % 2 + 1
        if (x, who) in seen:
            assert seen[x, who] == (turns, count)
            continue
        seen[x, who] = (turns, count)
        options = dict(moves(x))
        if not options:
            assert x == answer.digits and count == int(answer.extra)
            assert who != answer.winner and turns == answer.forced_length
            continue
        if who == answer.winner:
            requested = strategy(x, answer.extra)
            options = {requested: options[requested]}
        for (kind, i), y in options.items():
            if kind == "S":
                assert i == 2 and count == 0
            if x[1] == 0 and x[2] == 3 and kind == "C":
                max_delay = 1
            todo.append((y, turns+1, count+(kind == "S")))
    return len(seen), max_delay


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    total = delayed = 0
    for n in [*range(501), 602, 765, 2366, 4731, 16938, 137862]:
        visited, delay = check(n, full=(n <= 150))
        total += visited
        delayed += delay
    assert solve(74)[1:] == (48, True, 1, 49)
    assert solve(2366).extra is False
    assert solve(137862).extra is True
    print("Unrestricted minimax through 150 units", minimax.cache_info().currsize, "states")
    print("All replies on 507 starts", total, "nodes with", delayed, "starts allowing delay")
    print("First corrections", [n for n in range(501) if solve(n).extra])


if __name__ == "__main__":
    main()
