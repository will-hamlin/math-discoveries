"""Check the finite Chomp certificate by direct play and an independent table."""

import re
from itertools import combinations_with_replacement
from pathlib import Path

LEAN = Path(__file__).resolve().parent / "lean"
N = 41
PAIRS = ((1, 0), (2, 2), (4, 5), (5, 7), (6, 9), (7, 11),
         (9, 14), (11, 17), (12, 19), (14, 22), (15, 24))

if not __debug__:
    raise SystemExit("Run with assertions enabled")


def direct(n):
    """Classify every legal triple in an order with all children already known."""
    lost = set()
    for p in range(1, n + 1):
        for q in range(p + 1):
            for r in range(q + 1):
                if (not any((x, min(q, x), min(r, x)) in lost for x in range(1, p))
                        and not any((p, x, min(r, x)) in lost for x in range(q))
                        and not any((p, q, x) in lost for x in range(r))):
                    lost.add((p, q, r))
    return lost


def column_table(n):
    """Rebuild by column in sets, without reading any Lean data."""
    f = []
    past = []
    diag = set()
    for q in range(n):
        past.append(set(diag))
        col = []
        for r in range(q + 1):
            if r < q and f[q-1][r] < q:
                value = f[q-1][r]
            else:
                value = 1
                while value in past[r] or value in col:
                    value += 1
                assert value >= q
                past[r].add(value)
            col.append(value)
        diag.add(col[q])
        f.append(col)
    return f


def packed_table():
    src = (LEAN / "Table41.lean").read_text(encoding="utf-8")
    numbers = [int(s, 16) for s in re.findall(r"0x[0-9a-f]+", src)]
    assert len(numbers) == N
    return [[(v >> (12*r)) % 4096 for r in range(q+1)]
            for q, v in enumerate(numbers)]


def check_budget(g):
    prior = lambda r: [g[t][min(t, r)] for t in range(N)]
    b = []
    for r in range(N):
        if g[-1][r] < N:
            b.append(0)
        else:
            b.append(1 + max([0, max(prior(r)) - N] + b))
    offsets = (LEAN / "Ten.lean").read_text(encoding="utf-8")
    block = offsets.split("def offsets : List Nat := [")[1].split("]")[0]
    assert b == [int(x) for x in block.split(",")]
    assert max(b) < N - 10 and max(max(row) for row in g) < 2*N - 10
    for r in range(N):
        if b[r]:
            assert 0 < b[r] and all(b[r] > v for v in b[:r])
            assert all(x < N + b[r] for x in prior(r))
            if r < 25:
                assert set(range(N, N+b[r])) <= {g[t][r] for t in range(r, N)}
        else:
            assert g[-1][r] < N
        if r >= 25:
            assert b[r] + 10 <= r
    assert tuple((b[r], r) for r in range(25) if b[r]) == PAIRS
    assert len(set(PAIRS)) == 11
    return b


def main():
    f = column_table(160)
    g = packed_table()
    assert f[:N] == g
    b = check_budget(g)
    for q, col in enumerate(f):
        for r, p in enumerate(col):
            if q >= N:
                assert p <= q + (b[r] if r < N else r - 10)
            if r >= 25 and (q >= 38 or p >= 64):
                assert p + 10 <= q + r
            if r >= 37:
                assert p + 10 <= q + r
    assert f[36][36] == 63 and f[37][37] == 64 and f[37][35] == 63
    assert f[49][24] == 64
    print("861 finite entries, 41 offsets and all 11 choices checked.")
    n = 100
    lost = direct(n)
    represented = {(f[q][r], q, r)
                   for r, q in combinations_with_replacement(range(n+1), 2)
                   if q <= f[q][r] <= n}
    assert represented == lost
    for p in range(64, n+1):
        near = {(x-y, z) for x, y, z in lost if x == p and y+z < x+10}
        assert near == set(PAIRS)
    old = {(63-y, z) for x, y, z in lost if x == 63 and y+z < x+10}
    assert old == set(PAIRS) | {(27, 36), (26, 35)}
    total = (n+1)*(n+2)*(n+3)//6 - 1
    print(f"Direct play through {n}: {total:,} boards, {len(lost):,} losing.")
    print(f"At width 63 there are {len(old)} qualifying shapes. "
          f"Each width from 64 to {n} has exactly 11.")


if __name__ == "__main__":
    main()
