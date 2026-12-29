"""Independent checks for a fixed three-row width and unbounded circumference."""

import argparse
from functools import cache

from cylinder import Cylinder, opening


def finite_proof(d):
    """Check the losing-position recurrence for all admissible words.

    First and current column, old machine state, number of cuts so
    far, single-letter flag, and a set of alternative runs. Unlike
    the Lean split, we keep the first-column debt in each run.
    """
    assert d[1] == (1,) * 8 + (0,)
    # Closed neighborhoods on the path of three sites.
    vertical = (0, 3, 7, 7, 6, 7, 7, 7)
    start = (0, 0, 0, 0, False, frozenset())
    states = [start]
    seen = {start}
    edges = 0
    for f, p, i, breaks, single, runs in states:
        # A nonzero first column must meet its predecessor unless
        # this is the one permitted break.
        if f and (not breaks or p & f):
            alternative = any(d[q][-1] and not a & ~p and not b & ~f
                              for q, a, b in runs)
            assert bool(d[i][-1]) != alternative, (f, p, i, breaks)
        for x in range(8):
            nb = breaks + int(bool(f and x and not (p & x)))
            if nb > 1 or (not f and not x):
                continue
            edges += 1
            # Reading column two pays any part of the first-column
            # debt it can. The rest is reserved for the last column.
            previous = {(q, a & ~x if single else a) for q, a, b in runs if not b & ~x}
            current = set()
            for y in range(8):
                if x & ~y:
                    continue
                need = y & ~(vertical[x] | p)
                if x != y and d[i][y] != 1:
                    current.add((d[i][y], 0 if f else need, need if f else 0))
                for q, a in previous:
                    if d[q][y] != 1:
                        current.add((d[q][y], a, need))
            s = (f or x, x, d[i][x], nb, not f, frozenset(current))
            if s not in seen:
                seen.add(s)
                states.append(s)
    assert (len(states), edges) == (60091, 245023)
    print(f"All-length test passed on {len(states):,} states and {edges:,} transitions.")


def moves_for_start(n, row):
    """Explicit new neighbors. This routine is used only for n >= 3."""
    x = 1 << row
    neighbors = [(1, x), (n - 1, x)]
    for j in range(3):
        if abs(j - row) == 1:
            neighbors.append((0, 1 << j))
    for mask in range(1, 1 << len(neighbors)):
        move = [0] * n
        for i, (column, weight) in enumerate(neighbors):
            if mask >> i & 1:
                move[column] |= weight
        yield tuple(move)


def winners(n, row, g):
    return {m for m in moves_for_start(n, row)
            if g.marked((m[0] | (1 << row),) + m[1:])}


def check_rule(g):
    d = g.rows
    for a in range(8):
        for b in range(8):
            i = d[d[0][a]][b]
            for _ in range(25):
                i = d[i][0]
            assert d[d[d[i][0]][0]][0] == i
    # Every starting word with a reply is a,b, 0 repeated t times, c.
    # For t >= 25 (n >= 28) the same state recurs after three zeros.
    # A one-stone start uses this form too, with b = c = 0.
    for n in range(1, 31):
        for row in range(3):
            x = 1 << row
            start = (x,) + (0,) * (n - 1)
            assert opening(n, row) == g.marked(start)
            if n < 3:
                continue
            wins = winners(n, row, g)
            ways, best = g.options(start)
            assert ways == len(wins) and bool(ways) != opening(n, row)
            if wins:
                assert best in wins
                assert sum(map(int.bit_count, best)) == min(
                    sum(map(int.bit_count, v)) for v in wins)
            if n >= 25:
                one = (0, x) + (0,) * (n-2)
                other = (0,) * (n-1) + (x,)
                all_sides = ((2 if row != 1 else 5), x) + (0,) * (n-3) + (x,)
                rule = (set() if opening(n, row) else
                        {one, other} if n % 3 == (0 if row == 1 else 2) else {all_sides})
                assert wins == rule
    assert winners(24, 0, g) == {(0, 1) + (0,) * 21 + (1,)}
    assert winners(27, 0, g) == {(2, 1) + (0,) * 24 + (1,)}
    assert not any(opening(19, r) for r in range(3)) and opening(22, 0)
    print("All opening rows, the exact onset, the response rule and both puzzle cases passed.")


def unpack(n, x):
    return tuple((x >> (3*i)) & 7 for i in range(n))


def literal(g, n):
    """Generate the graph from individual coordinates, then take every
    nonempty subset of available sites after every reachable position.
    Compute the answer recursively without using the proposed solver.
    """
    sites = [(i, j) for i in range(n) for j in range(3)]
    adj = []
    for i, j in sites:
        mask = 0
        for k, (u, v) in enumerate(sites):
            if ((i == u and abs(j-v) == 1) or
                    (j == v and i != u and u in ((i+1) % n, (i-1) % n))):
                mask |= 1 << k
        adj.append(mask)
    moves = 0

    @cache
    def losing(s):
        nonlocal moves
        available = 0
        for j, mask in enumerate(adj):
            if s >> j & 1:
                available |= mask
        available &= ~s
        wins = []
        change = available
        while change:
            moves += 1
            if losing(s | change):
                wins.append(change)
            change = (change - 1) & available
        board = unpack(n, s)
        assert g.losing(board) == (not wins), (n, board)
        ways, best = g.options(board)
        assert ways == len(wins), (board, ways, len(wins))
        if wins:
            m = sum(x << (3*i) for i, x in enumerate(best))
            assert m in wins and m.bit_count() == min(map(int.bit_count, wins))
        else:
            assert best is None
        return not wins

    for i in range(3*n):
        assert losing(1 << i) == opening(n, i % 3)
    count = losing.cache_info().currsize
    losing.cache_clear()
    return count, moves


def main():
    if not __debug__:
        raise SystemExit("Use Python without -O for these tests")
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--full", action="store_true", help="literal play through six columns")
    args = cli.parse_args()
    g = Cylinder()
    finite_proof(g.rows)
    check_rule(g)
    for invalid in ((), (0,), (5,), (1, 4), (1, 0, 2, 0), (8,)):
        try:
            g.losing(invalid)
        except ValueError:
            pass
        else:
            raise AssertionError(("Invalid board accepted", invalid))
    last = 6 if args.full else 4
    pos = moves = 0
    for n in range(1, last + 1):
        p, m = literal(g, n)
        pos += p
        moves += m
    print(f"Literal play, widths 1 through {last}: {pos:,} positions, {moves:,} moves.")


if __name__ == "__main__":
    main()
