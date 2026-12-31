"""Literal mex on ordered piles, plus an independently checked period certificate."""

from itertools import product
from math import prod

from many import bounds, cap, solve


def box(a, piles, width):
    # Work in the Cartesian box, without identifying equal or permuted piles.
    # No offsets, cap, period, xor or lower bound is used to get these values.
    table = {}
    for u in product(*(range(b+1) for b in piles)):
        for i in range(a+1):
            row = []
            table[i, u] = row
            previous = set()
            for c in range(width):
                options = set(previous)
                for j in range(i):
                    options.update(table[j, u][:c+1])
                for k, b in enumerate(u):
                    for r in range(b):
                        v = u[:k] + (r,) + u[k+1:]
                        for j in range(i+1):
                            options.add(table[j, v][c])
                g = 0
                while g in options:
                    g += 1
                row.append(g)
                previous.add(g)
    return table


def same(table, c, d):
    for (i, u), row in table.items():
        assert sum(u) < 32 and c % 32 == d % 32 == 0
        left = {v-c for v in row[:c] if v >= c+i}
        right = {v-d for v in row[:d] if v >= d+i}
        if left != right:
            return False
    return True


def example():
    u = (2, 7, 7)
    table = box(1, u, 160)
    # Every follower has the same marks at the two aligned boundaries.
    # The deterministic block rule therefore repeats every 96 columns.
    assert same(table, 64, 160)
    assert not same(table, 32, 128)
    row = table[1, u]
    d = [v-c for c, v in enumerate(row)]
    pattern = (13, 11, 13, 11, 5, 12, 5, 9, 13, 11, 13, 11,
               12, 5, 5, 12, 13, 11, 13, 11, 5, 5, 12, 9)
    assert all(d[c] == pattern[c % 24] for c in range(24, 160))
    assert d[23] != d[47]
    for p in range(1, 24):
        assert any(pattern[t] != pattern[(t+p) % 24] for t in range(24))
    law = solve(1, u)
    assert law.head == tuple(d[:24]) and law.cycle == pattern
    assert law(10**100) == 10**100 + 13
    assert solve(1, (0, 7, 2, 0, 7)) == law
    print("Verified the five-heap example, including least period and onset.")
    return len(table) * 160


def main():
    checked = example()
    laws = 0
    for a, piles, width in [(5, (2, 3, 4), 96), (3, (1, 1, 2, 2), 80),
                             (5, (1, 1, 1, 1, 1), 48), (1, (24,), 600),
                             (8, (), 16), (1, (1, 9), 144)]:
        table = box(a, piles, width)
        assert len(table) == (a+1) * prod(x+1 for x in piles)
        for (i, u), row in table.items():
            law = solve(i, u)
            assert [law(c) for c in range(width)] == row, (i, u)
            start, period = bounds(sum(u))
            assert len(law.head) <= start and period % len(law.cycle) == 0
            if i >= cap(sum(u)):
                assert all(g == i + sum(u) + c for c, g in enumerate(row))
            laws += 1
            checked += len(row)
    zushi = solve(1, (24,))
    assert (len(zushi.head), len(zushi.cycle)) == (410, 96)
    assert solve(10**100, (3, 7, 1))(999) == 10**100 + 1010
    print("Compared", laws, "laws with ordered-pile mex.")
    print("Literal positions including the example", checked)


if __name__ == "__main__":
    main()
