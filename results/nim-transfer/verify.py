"""Check all winning replies by four-pile minimax, then recompute a period
certificate from absolute values, without the solver's compressed states.
"""

from itertools import product

from solve import Table, solve, state_bound


def options(b, a, c, d):
    for q in range(d):
        yield b, a, c, q
    for i in range(a+1):
        if i < a:
            yield b, i, c, d
        for j in range(b):
            yield j, i, c, d
        for t in range(c):
            yield b, i, t, d


def literal():
    table = Table(7)
    lost = set()
    count = moves = 0
    for x in product(range(8), range(6), range(8), range(23)):
        replies = {z for z in options(*x) if z in lost}
        if not replies:
            lost.add(x)
        a = solve(*x, table=table)
        if set(a.moves()) != replies or len(replies) != a.count:
            raise ValueError(("all winning moves", x, a, replies))
        if (a.value == x[-1]) != (x in lost):
            raise ValueError(("loss", x))
        count += 1
        moves += len(replies)
    print(f"Minimax checked {count:,} positions and all {moves:,} winning replies.")


def absolute(a, b, n):
    # Process one complete row at a time. 'earlier' is the full set of
    # values available by lowering the right end, possibly with the middle.
    g = []
    for i in range(a+1):
        g.append([])
        for j in range(b+1):
            earlier = set()
            row = []
            for c in range(n):
                for h in range(i):
                    earlier.add(g[h][j][c])
                column = {g[h][v][c] for h in range(i+1) for v in range(j)}
                mex = 0
                while mex in earlier or mex in column:
                    mex += 1
                earlier.add(mex)
                row.append(mex)
            g[i].append(row)
    return g


def certificate():
    # Width 24. This is a fresh computation of the middle-size one case
    # in the Zushi workshop and independent checks of the larger family.
    b, n = 24, 672
    table = Table(b)
    if (table.start, table.period) != (480, 96):
        raise ValueError("common period")
    if state_bound(4) != 48 or table.start + table.period > (state_bound(b)+1)*32:
        raise ValueError("bound")
    if table.profile(1, 24) != (410, 96):
        raise ValueError("one-stone profile")
    g = absolute(7, b, n)
    for i, slab in enumerate(g):
        for j, row in enumerate(slab):
            for c, value in enumerate(row):
                if table.value(i, j, c) != value:
                    raise ValueError(("absolute mex", i, j, c))
            if not i:
                continue
            for c in (480, 576):
                # Reconstruct the earlier values in this row directly.
                if c == 480:
                    old = {v-c for h in range(i+1) for v in g[h][j][:c] if v >= c+i}
                else:
                    new = {v-c for h in range(i+1) for v in g[h][j][:c] if v >= c+i}
                    if new != old:
                        raise ValueError(("past", i, j))
    # Check the entire family, including layers above seven, against
    # absolute sets at the two block boundaries. Only i < cost(j) matters.
    for j in range(1, b+1):
        for i in range(1, (1 << j.bit_length())-j):
            def past(c):
                return {w-c for h in range(i+1) for u in range(c)
                        if (w := table.value(h, j, u)) >= c+i}
            if past(480) != past(576):
                raise ValueError(("full signature", i, j))
    vals = g[1][24]
    if vals[409] + 96 == vals[505] or any(
        all(vals[t] + step == vals[t+step] for t in range(480, 576))
        for step in range(1, 96)
    ):
        raise ValueError("least onset or period")
    for t in [0, 1, 10**100]:
        c = 540 + 96*t
        expected = {(17, 1, c, c+18), (24, 1, c-7, c+18)}
        ans = solve(24, 1, c, c+18, table)
        if set(ans.moves()) != expected or ans.value != c+19:
            raise ValueError(("two sevens", t))
        if solve(24, 1, c, c+19, table).count != 0:
            raise ValueError(("neighbor", t))
    huge = 10**100
    x = solve(24, huge, 96*huge+540, 96*huge+640, table)
    if x.count != huge-51 or x.interval[:2] != (76, huge):
        raise ValueError("compressed interval")
    print("Absolute row checks passed. Common onset 480 and period 96 suffice.")
    print("Both seven-stone replies and the 10^100 - 51 reply count passed.")


if __name__ == "__main__":
    literal()
    certificate()
