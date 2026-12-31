"""Solve SetNim on a path of three piles plus an independent fourth pile.

Run "python solve.py LEFT MIDDLE RIGHT INDEPENDENT". The smaller end
controls table size. Large ends on both sides may be expensive.
"""

from argparse import ArgumentParser
from array import array
from dataclasses import dataclass
from math import prod


def cost(j):
    return (1 << j.bit_length()) - j if j else 0


def state_bound(b):
    """Number of possible compressed states for all auxiliary heights."""
    return prod(min(t+1, cost(j)) for j in range(1, b+1) for t in range(j))


def _signature(history, a, b):
    # Nested bit vectors encode the same cutoffs as the labels in Blocks.lean.
    # The level-zero history is empty at every aligned boundary.
    return tuple(
        history[i][j] & ((1 << j) - (1 << i))
        for j in range(1, b+1)
        for i in range(1, min(cost(j), a+1))
    )


def _block(b, a, m, old):
    """Work in local units. Position k in this block denotes C+k."""
    out = array("I")
    for k in range(m):
        col = [0] * (b+1)
        for i in range(a+1):
            history = old[i]
            prior = old[i-1] if i else None
            left = 0
            for j in range(b+1):
                # old[i][j] records all earlier columns in this row up to level i.
                # prior[j] also contains the current column at smaller levels.
                seen = history[j] | (prior[j] if i else 0)
                banned = seen | left | col[j]
                bit = ~banned & (banned+1)
                value = bit.bit_length()-1
                out.append(value)
                history[j] = seen | bit
                # This prefix contains current-column entries only.
                left |= col[j] | bit
                col[j] = left
    return out, [[v >> m for v in row] for row in old]


class Table:
    """One set of layers through b, optionally limited to middle sizes through a.

    If last is finite, stop once that end size has been included. Otherwise
    run to recurrence. Values stored per block are relative to its start.
    """

    def __init__(self, b, a=None, last=None):
        if b < 0 or (a is not None and a < 0) or (last is not None and last < 0):
            raise ValueError("Use nonnegative pile sizes")
        self.b = b
        self.a = max(b-1, 0) if a is None else max(0, min(a, b-1))
        self.m = m = 1 << b.bit_length()
        self.start = self.period = None
        self.blocks = []
        old = [[0] * (b+1) for _ in range(self.a+1)]
        seen = {}
        while True:
            c = m * len(self.blocks)
            if c:
                sig = _signature(old, self.a, b)
                if sig in seen:
                    self.start = seen[sig]
                    self.period = c - self.start
                    break
                if last is not None and last < c:
                    break
                seen[sig] = c
            data, old = _block(b, self.a, m, old)
            self.blocks.append(data)

    def value(self, i, j, c):
        if min(i, j, c) < 0:
            raise ValueError("Use nonnegative pile sizes")
        if i >= cost(j):
            return i+j+c
        if not i:
            return j ^ c
        if i > self.a or j > self.b:
            raise ValueError("Query exceeds the stored layers")
        q, k = divmod(c, self.m)
        if q >= len(self.blocks):
            if self.start is None:
                raise ValueError("End pile exceeds the finite prefix")
            q = (self.start + (c-self.start) % self.period) // self.m
        idx = (k * (self.a+1) + i) * (self.b+1) + j
        return c-k + self.blocks[q][idx]

    def profile(self, i, j):
        """Least onset and least eventual period of value(i,j,c)-c."""
        if self.start is None:
            raise ValueError("Use a full table")
        start, period = self.start, self.period
        values = [self.value(i, j, c) - c for c in range(start+period)]
        tail = values[start:]
        pi = [0]*period
        for k in range(1, period):
            h = pi[k-1]
            while h and tail[k] != tail[h]:
                h = pi[h-1]
            pi[k] = h + (tail[k] == tail[h])
        step = period - pi[-1]
        if period % step:
            step = period
        while start and values[start-1] == values[start-1+step]:
            start -= 1
        return start, step


@dataclass(frozen=True)
class Answer:
    value: int
    singles: tuple
    interval: tuple | None
    reversed_ends: bool

    @property
    def count(self):
        if self.interval is None:
            return len(self.singles)
        lo, hi, *_ = self.interval
        return len(self.singles) + hi - lo + 1

    def moves(self):
        """Iterate destinations. Avoid materializing huge intervals."""
        yield from self.singles
        if self.interval:
            lo, hi, b, d = self.interval
            for i in range(lo, hi+1):
                t = d-b-i
                yield (t, i, b, d) if self.reversed_ends else (b, i, t, d)


def solve(left, middle, right, independent, table=None):
    if min(left, middle, right, independent) < 0:
        raise ValueError("Use nonnegative pile sizes")
    reverse = left > right
    b, c = sorted((left, right))
    a, d = middle, independent

    def value(i, j, t):
        nonlocal table
        if i >= cost(j):
            return i+j+t
        if i == 0:
            return j ^ t
        if table is None:
            table = Table(b, a, last=c)
        return table.value(i, j, t)

    g = value(a, b, c)
    if d == g:
        return Answer(g, (), None, reverse)
    singles = [(left, a, right, g)] if d > g else []
    if d > a + b + c:
        return Answer(g, tuple(singles), None, reverse)

    def end_move(j, i, t):
        return (t, i, j, d) if reverse else (j, i, t, d)

    # Change the smaller end, with or without a simultaneous middle move.
    for j in range(b):
        for i in range(max(0, d-c-j), min(a, d-c+j)+1):
            if value(i, j, c) == d:
                singles.append(end_move(j, i, c))
    # Keep that end. The unsaturated levels are bounded in number by b.
    k = cost(b)
    for i in range(min(k, a+1)):
        for t in range(max(0, d-i-b), min(c, d-i+b)+1):
            if value(i, b, t) == d:
                singles.append(end_move(b, i, t))
    # All larger middle sizes give the sum. If the interval is nonempty
    # then a >= k, so d != g forces a strict decrease here.
    lo, hi = max(k, d-b-c), min(a, d-b)
    interval = (lo, hi, b, d) if lo <= hi else None
    return Answer(g, tuple(singles), interval, reverse)


def main():
    cli = ArgumentParser(description=__doc__)
    for arg in ("left", "middle", "right", "independent"):
        cli.add_argument(arg, type=int)
    args = cli.parse_args()
    ans = solve(**vars(args))
    print("Three-pile value", ans.value)
    print("Winning destinations", ans.count)
    if not ans.count:
        print("Losing position.")
    for x in ans.singles:
        print(x)
    if ans.interval:
        lo, hi, b, d = ans.interval
        t = f"{d-b}-i"
        pattern = f"({t}, i, {b}, {d})" if ans.reversed_ends else f"({b}, i, {t}, {d})"
        print(pattern, f"for {lo} <= i <= {hi}")


if __name__ == "__main__":
    main()
