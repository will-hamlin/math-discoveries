"""Independent tests of the hidden-row strategy and the counting inequalities."""

from math import comb
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise SystemExit("Assertions must be enabled")

# Only the game engines are shared. Derive every count below from their outputs.
games = run_path(str(Path(__file__).resolve().parents[1] / "chomp-growth" / "verify.py"))
direct, table = games["direct"], games["table"]


def strategy(limit, f):
    """Try every legal first bite. Store its row and the new length of that row."""
    lost = direct(limit)
    actual = {(f[r][q], q, r)
              for q in range(limit+1) for r in range(q+1) if q <= f[r][q] <= limit}
    assert actual == lost

    def wins(p, q, r):
        result = {(1, x) for x in range(1, p) if (x, min(q, x), min(r, x)) in lost}
        result.update((2, x) for x in range(q) if (p, x, min(r, x)) in lost)
        result.update((3, x) for x in range(r) if (p, q, x) in lost)
        return result

    count = 0
    for p in range(1, limit+1):
        opening = wins(p, p, p)
        assert len(opening) == 1
        row, z = next(iter(opening))
        assert row in (2, 3)
        assert max(r for x, _, r in lost if x == p) == z
        assert p+1579 <= 1663*(p-z)
        assert any(x == p and r == z for x, _, r in lost)
        all_moves = opening.copy()
        hits = {}
        for q in range(z+1, p+1):
            # The chosen square must work without knowing r.
            available = None
            for r in range(z+1, q+1):
                w = wins(p, q, r)
                all_moves.intersection_update(w)
                current = {u for b, u in w if b == row}
                available = current if available is None else available & current
                count += 1
            assert len(available) == 1
            hits[q] = next(iter(available))
        if row == 2:
            assert all_moves == {(2, z)} and set(hits.values()) == {z}
        else:
            assert len(set(hits.values())) == len(hits)
            assert bool(all_moves) == (p == z+1)
        if p == 9:
            assert hits == {7: 2, 8: 0, 9: 6}
    print(f"All {comb(limit+3, 3)-1:,} boards through width {limit} agree with direct play.")
    print(f"Checked every winning first bite on {count:,} boards above the exact thresholds.")


def sequences(f):
    d = [row[r] for r, row in enumerate(f)]
    top = len(d)-1
    starts = {row[-1]: r for r, row in enumerate(f) if row[-1] <= top}
    a = [0]
    spent = [0]
    for p in range(1, top+1):
        a.append(a[-1]+int(p in starts))
        cost = 0
        if p in starts:
            r = starts[p]
            assert 2*a[p] <= p <= 3*a[p]-1
            assert a[p]+(p+1)//5 <= r <= 2*a[p]-1
            assert p < d[r]
            cost = max(0, r+1-(p-a[p]))
            assert 10*a[p]+2 <= 4*p+5*cost and 6*a[p] <= 4*r+cost+2
            assert cost == sum(d[j] > p for j in range(r+1))
        spent.append(spent[-1]+cost)
    for q in range(top+1):
        assert 2495*q+1621 <= 1663*d[q] and 832*d[q] <= 1663*q+874
        assert 832*q <= 2495*a[q]+874 and 1663*a[q] <= 831*q+42
        for r in range(q+1):
            p = f[r][q]
            assert 832*p+r <= 832*(q+r)+874
            assert p+1579 <= 1663*(p-r)
    print(f"Checked both inequalities on {comb(top+2, 2):,} table entries.")
    return d, a, starts, spent


def window(n, q, f, d, a, starts, spent):
    """Recompute both counts, including the turn from the diagonal onto row n."""
    assert n <= q < f[n][q]
    trace = [f[min(j, n)][j] for j in range(q)]
    prefix = [f[r][q] for r in range(n)]
    old, current = set(trace), set(prefix)
    common = old & current
    assert len(old) == q and len(current) == n
    assert set(range(1, f[n][q])) <= old | current
    assert all(y > q for y in common)
    loss = q+n+1-f[n][q]
    assert len(common) <= loss
    assert sum(y > q for y in trace+prefix) == n
    C = W = Z = H = 0
    for j, y in enumerate(trace):
        h = min(j, n)
        c = sum(f[r][j] in old for r in range(h))
        w = sum(x <= y for x in prefix[h:])
        b = sum(x > y for x in prefix[:h])
        assert c+w <= b+len(common)*(y > q)
        C, W, H = C+c, W+w, H+b
    for r, y in enumerate(prefix):
        need = {trace[j] for j in range(r+1, q) if trace[j] < y}
        work = [f[r][j] for j in range(r+1, q) if f[r][j] in old]
        z = sum(x >= y for x in work)
        assert need <= common | set(work)
        assert len(need)+z <= len(work)+len(common)*(y > q)
        Z += z
    assert C+W <= H+len(common)*sum(t > q for t in trace)
    assert H+Z <= C+len(common)*sum(t > q for t in prefix)
    assert W+Z <= n*len(common) <= n*loss
    m = (n+1)//2
    # A row r that will ever freeze does so before D(r), so this split is exact.
    assert all(d[r] <= n for r in range(m))
    end = {r: p for p, r in starts.items() if r < m}
    assert all(p <= n for p in end.values())
    perm = set(range(m)) - end.keys()
    i = len(perm)
    pairs = sum(r < t < p for r, p in end.items() for t in perm)
    assert pairs == sum(t-sum(j < t for j in perm)-a[t] for t in perm)
    assert pairs <= W+Z and spent[n] <= W
    assert 4*sum(max(0, 5*a[t]-2*t) for t in range(m)) <= 25*spent[m]
    assert 2*i*i <= 20*pairs+25*spent[m]+14*i
    assert max(0, m-3*i)**2 <= 3*(spent[n]-spent[m])
    assert 6*i*i+25*max(0, m-3*i)**2 <= 135*n*loss+42*i
    assert n <= 832*loss+42


def main():
    f = table(1000)
    strategy(64, f)
    data = sequences(f)
    tests = [(n, q) for q in range(81) for n in range(q+1) if f[n][q] > q]
    tests += [(n, q) for q in (101, 151, 219, 330, 500)
              for n in (0, q//7, q//2, q-2, q-1, q) if f[n][q] > q]
    for n, q in tests:
        window(n, q, f, *data)
    print(f"Both counts and all intermediate estimates agree in {len(tests):,} windows.")


if __name__ == "__main__":
    main()
