"""Exhaust the game DAG, including every terminal length, for small starts."""
from functools import cache
from itertools import product
from pathlib import Path
from runpy import run_path

rules = run_path(str(Path(__file__).resolve().parents[1] / "zeckendorf" / "verify.py"))
moves = rules["moves"]
direct = rules["direct"]


def minimum(n, c, k):
    """Return the exact minimum and greedy digits in low-to-high order."""
    w, p = [1], [0]
    sw, sp = [0, 1], [0, 0]
    while w[-1] < n:
        j = len(w)
        low = max(0, j-k-1)
        w.append(c*(sw[j] - sw[low]) + int(j <= k))
        p.append(1 + c*(sp[j] - sp[low]))
        sw.append(sw[-1] + w[-1])
        sp.append(sp[-1] + p[-1])
    out = []
    length = 0
    for wi, pi in zip(reversed(w), reversed(p)):
        d, n = divmod(n, wi)
        assert 0 <= d <= c
        out.append(d)
        length += d*pi
    return length, rules["trim"](out[::-1])


def exhaust(c, k):
    @cache
    def solve(x):
        # Store every attainable length and the set of possible numbers of
        # proper splits at that length. Track the actual terminal boards.
        opts = tuple(moves(x, c, k))
        if not opts:
            return {0: {0}}, x
        table = {}
        terminals = set()
        for (tag, i), y in opts:
            vals, end = solve(y)
            terminals.add(end)
            extra = int(tag == "S" and i > 0)
            for a, counts in vals.items():
                table.setdefault(a+1, set()).update(v+extra for v in counts)
        assert len(terminals) == 1
        if all(u <= c for u in x[1:]):
            assert len(table) == max(table)-min(table)+1
        assert all(len(counts) == 1 for counts in table.values())
        assert len({a-v for a, counts in table.items() for v in counts}) == 1
        return table, terminals.pop()
    return solve


def replay_greedy(x, c, k):
    turns = 0
    while True:
        opts = list(moves(x, c, k))
        if not opts:
            return turns, x
        top = max(i for (_, i), _ in opts)
        [(move, x)] = [(m, y) for m, y in opts if m[1] == top]
        assert move == ("S", 0) or move[0] == "C"
        turns += 1


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    starts = boards = 0
    for c, k in product(range(1, 5), range(1, 6)):
        solve = exhaust(c, k)
        for n in range(51):
            x = (n,) if n else ()
            table, z = solve(x)
            least, most = min(table), max(table)
            assert minimum(n, c, k) == replay_greedy(x, c, k) == (least, z)
            assert direct(n, c, k)[3] == most
            assert table == {i: {i-least} for i in range(least, most+1)}
            starts += 1
        boards += solve.cache_info().currsize
        solve.cache_clear()
    print(starts, "unit starts,", boards, "states with all lengths checked")
    for c, k in product(range(1, 5), range(1, 33)):
        solve = exhaust(c, k)
        table, z = solve((0, c+1) + (c,)*k)
        assert table == {1: {0}, k+2: {k+1}}
        assert z == (0, 1) + (0,)*k + (1,)
        solve.cache_clear()
    print("128 boards with arbitrarily large gaps in the length set passed")
    for n in (15, 46, 10**9):
        print(f"Tribonacci, n={n}, interval [{minimum(n, 1, 2)[0]}, {direct(n, 1, 2)[3]}]")


if __name__ == "__main__":
    main()
