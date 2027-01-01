"""Finite examples and arithmetic for the three-row Chomp period estimates."""

from math import comb, gcd, prod

if not __debug__:
    raise SystemExit("Run without -O to enable the checks")


def play(limit):
    """Classify all valid boards by actually taking safe bites."""
    lost = set()
    for p in range(1, limit + 1):
        for q in range(p + 1):
            for r in range(q + 1):
                if any((t, min(q, t), min(r, t)) in lost for t in range(1, p)):
                    continue
                if any((p, t, min(r, t)) in lost for t in range(q)):
                    continue
                if any((p, q, t) in lost for t in range(r)):
                    continue
                lost.add((p, q, r))
    return lost


def build(last_row, end):
    """Absolute positive mex, with the earlier diagonal as the initial history."""
    f = []
    diagonal = 1  # exclude zero
    columns = [0] * (end + 1)
    for r in range(last_row + 1):
        row = [None] * r
        seen = diagonal
        fixed = None
        for q in range(r, end + 1):
            if fixed is None:
                allowed = ~(seen | columns[q])
                p = (allowed & -allowed).bit_length() - 1
                assert q <= p <= q + r + 1
                seen |= 1 << p
                if p == q:
                    assert q <= 2 * r
                    fixed = p
            else:
                p = fixed
            columns[q] |= 1 << p
            row.append(p)
        diagonal |= 1 << row[r]
        f.append(row)
    return f


def snapshot(f, last_row, q):
    """Full joint state before column q. None denotes an already frozen row."""
    states = []
    for r in range(last_row + 1):
        if f[r][q - 1] < q:
            states.append(None)
        else:
            old = {f[min(t, r)][t] for t in range(q)}
            state = frozenset(p - q for p in old if p >= q)
            assert all(0 <= i <= r for i in state)
            states.append(state)
    return tuple(states)


def advance(states):
    """One autonomous column step. Ignore frozen values strictly below q."""
    used, next_states, offsets = set(), [], []
    for r, state in enumerate(states):
        if state is None:
            next_states.append(None)
            offsets.append(0)
            continue
        d = 0
        while d in state or d in used:
            d += 1
        assert d <= r + 1
        used.add(d)
        offsets.append(d)
        next_states.append(frozenset(x - 1 for x in state | {d} if x) if d else None)
    return tuple(next_states), tuple(offsets)


def certificate(f, last, start, word):
    """Test equality of the entire state, not only a finite run of one row."""
    h = len(word)
    initial = snapshot(f, last, start)
    state = initial
    for q in range(start, start + h):
        state, offsets = advance(state)
        expected = tuple(max(0, row[q] - q) for row in f[:last + 1])
        assert offsets == expected and offsets[-1] == word[q - start]
        assert state == snapshot(f, last, q + 1)
    assert state == initial
    assert all(word[k:] + word[:k] != word for k in range(1, h))
    assert f[last][start - 1] - (start - 1) != word[-1]
    print(f"Rows 0..{last}: least common period {h}, onset {start}, "
          f"last row {word}, {initial.count(None)} frozen.")


def landau(n):
    """Use at most one power per prime. The index bounds their total cost."""
    g = [1] * (n + 1)
    for p in range(2, n + 1):
        if any(p % a == 0 for a in range(2, p)):
            continue
        old = g.copy()
        power = p
        while power <= n:
            for i in range(power, n + 1):
                g[i] = max(g[i], power * old[i - power])
            power *= p
    return g


def by_cycles(total, lo=1, order=1):
    """Exhaustively compare all cycle types, including fixed points."""
    if total == 0:
        return order
    return max((by_cycles(total - x, x, order * x // gcd(order, x))
                for x in range(lo, total + 1)), default=0)


def estimates(g, r, sizes):
    n = r + 1
    b = prod(g[1:n + 1])
    ours = 2 * n + n ** 6 * b
    previous = 4 * prod(comb(k, k // 2) for k in range(1, n))
    bits = (b.bit_length(), ours.bit_length(), previous.bit_length())
    assert bits == sizes and ours < previous
    print(f"r={r}: bit lengths of period bound, onset bound and "
          f"earlier 4 times binomial product: {bits}")


def deletion(f, bound):
    """Recover each source using just earlier starts and their finite rows."""
    diagonal = {row[r] for r, row in enumerate(f)}
    starts = [p for p in range(1, bound + 1) if p not in diagonal]
    free = list(range(bound + 1))
    deleted = {}
    row_by_width = {}
    sources, counts, hosts = [], [], []
    skips = []
    for rank, p in enumerate(starts, 1):
        hits = {v for v, history in deleted.items() if p in history}
        s = free.pop(rank - len(hits))
        # Check the prediction only after selecting the surviving row by rank.
        assert s < p and f[s][p] == p
        assert sum(f[b][p] == p for b in range(p)) == 1
        booked = {b for b in range(p) if p in f[b][b:p]}
        assert len(booked) == rank
        assert {row_by_width[v] for v in hits} == booked & set(sources)
        old = set(sources)
        for i, r in enumerate(sources):
            common_count = len(hosts[i] & old)
            crossing = len(hits) - common_count > rank - (i + 1)
            assert crossing == (s < r)
        if sources:
            assert (s < sources[-1]) == (len(hits) >= counts[-1] + 2)
            skipped = (booked - hosts[-1]) & set(sources[:-1])
            if skipped:
                skips.append((starts[rank - 2], p, sorted(skipped)))
        deleted[p] = set(f[s][s:p])
        row_by_width[p] = s
        sources.append(s)
        counts.append(len(hits))
        hosts.append(booked)
    assert len(starts) == 389 and len(skips) == 32 and skips[0] == (17, 19, [10])
    assert max(len(rows) for _, _, rows in skips) == 1
    assert [counts[starts.index(v)] for v in (17, 19)] == [1, 2]
    print(f"Recovered {len(starts)} start rows, checked {comb(len(starts), 2):,} "
          f"pairs through width {bound}.")


def main():
    f = build(940, 940)
    width = 48
    assert play(width) == {(f[r][q], q, r) for q in range(width + 1)
                           for r in range(q + 1) if q <= f[r][q] <= width}
    print(f"Direct game-tree comparison: {comb(width + 3, 3) - 1:,} boards.")
    certificate(f, 120, 170, (72, 70))
    certificate(f, 402, 571, (236, 237, 237, 234))
    deletion(f, 940)
    g = landau(403)
    assert all(g[i] == by_cycles(i) for i in range(26))
    estimates(g, 120, (2292, 2334, 6890))
    estimates(g, 402, (16992, 17044, 79418))


if __name__ == "__main__":
    main()
