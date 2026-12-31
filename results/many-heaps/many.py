"""Tabulate the eventual additive law with any number of ordinary piles.

Pass the auxiliary size first, followed by the fixed ordinary piles.
The last (growing) ordinary pile may be supplied with --at.
"""

import argparse
from dataclasses import dataclass
from math import lcm


def cap(s):
    return (s + 1) ** 2 // 4 + 1


def bounds(s):
    """The uniform theorem. The solver below never builds this large table."""
    if s < 0:
        raise ValueError("negative depth")
    m = 1 << s.bit_length()
    ell = lcm(*range(1, s + 1))
    rank = s + cap(s)
    power = ell ** rank
    series = rank if ell == 1 else (power - 1) // (ell - 1)
    return (m << s) * series, m * power


def children(u):
    for i, b in enumerate(u):
        if i and b == u[i - 1]:
            continue
        for r in range(b):
            yield tuple(sorted(u[:i] + u[i + 1:] + ((r,) if r else ())))


def graph(u):
    successors = {}
    stack = [u]
    while stack:
        v = stack.pop()
        if v not in successors:
            successors[v] = set(children(v))
            stack.extend(successors[v])
    order = sorted(successors, key=lambda v: (sum(v), v))
    index = {v: i for i, v in enumerate(order)}
    return [(sum(v), [index[w] for w in successors[v]]) for v in order]


@dataclass(frozen=True)
class Law:
    head: tuple
    cycle: tuple

    def __call__(self, c):
        if c < 0:
            raise ValueError("negative last pile")
        if c < len(self.head):
            return c + self.head[c]
        return c + self.cycle[(c - len(self.head)) % len(self.cycle)]


def reduce_law(data, start):
    # The shortest period of the infinite tail divides this full cycle.
    tail = data[start:]
    n = len(tail)
    prefix = [0] * n
    for j in range(1, n):
        p = prefix[j - 1]
        while p and tail[p] != tail[j]:
            p = prefix[p - 1]
        prefix[j] = p + (tail[p] == tail[j])
    d = n - prefix[-1]
    p = d if n % d == 0 else n
    while start and data[start - 1] == data[start - 1 + p]:
        start -= 1
    return Law(tuple(data[:start]), tuple(data[start:start + p]))


def solve(a, piles):
    """Return least eventual period and earliest onset, via offset lists."""
    if a < 0 or any(b < 0 for b in piles):
        raise ValueError("negative heap")
    u = tuple(sorted(b for b in piles if b))
    s = sum(u)
    if not s or a >= cap(s):
        return Law((), (a + s,))
    m = 1 << s.bit_length()
    rows = graph(u)
    history = [[0] * (a + 1) for _ in rows]
    used = {}
    offsets = []
    while True:
        boundary = tuple(tuple(h) for h in history)
        if boundary in used:
            return reduce_law(offsets, used[boundary])
        used[boundary] = len(offsets)
        for t in range(m):
            here = []
            for (depth, options), old in zip(rows, history):
                # Bits are relative to the start of this block. 'past'
                # includes smaller auxiliary levels, even at this column.
                level = []
                past = 0
                column = 0
                for i in range(a + 1):
                    past |= old[i]
                    forbidden = past | ((1 << i) - 1)
                    for j in options:
                        forbidden |= here[j][i]
                    bit = (forbidden + 1) & ~forbidden
                    assert i <= bit.bit_length() - 1 <= t + depth + i
                    old[i] |= bit
                    past |= bit
                    column |= bit
                    level.append(column)
                here.append(level)
            offsets.append(bit.bit_length() - 1 - t)
        for (depth, _), old in zip(rows, history):
            for i in range(a + 1):
                old[i] = (old[i] >> (m + i)) << i
                assert old[i] >> (i + depth) == 0


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("auxiliary", type=int)
    cli.add_argument("fixed", type=int, nargs="*")
    cli.add_argument("--at", type=int, help="value at this last heap size")
    cli.add_argument("--offsets", action="store_true", help="show full law")
    args = cli.parse_args()
    law = solve(args.auxiliary, args.fixed)
    print("onset", len(law.head), "period", len(law.cycle))
    if args.at is not None:
        print("value", law(args.at))
    if args.offsets:
        print("prefix", *law.head)
        print("cycle", *law.cycle)


if __name__ == "__main__":
    main()
