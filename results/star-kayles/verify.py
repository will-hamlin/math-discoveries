"""Check Star Kayles using direct graph play, the recurrence and the supplied data."""
import argparse
import re
from functools import cache
from itertools import combinations
from pathlib import Path

from kayles import cuts, loses, mex, rows, value, winning_move

HERE = Path(__file__).resolve().parent


def legal_cuts(s, n):
    """Generate every nonempty subset of the edges at each vertex."""
    pairs = [(0, -i-1) for i in range(s)] + [(i, i+1) for i in range(n)]
    incident = {}
    for i, ends in enumerate(pairs):
        for v in ends:
            incident[v] = incident.get(v, 0) | (1 << i)
    result = set()
    for mask in incident.values():
        m = mask
        while m:
            result.add(m)
            m = (m - 1) & mask
    return result


def expand(s, family):
    kind, r, d, count = family
    if kind == "center":
        return {sum(1 << j for j in removed) | (d << s)
                for removed in combinations(range(s), s-r)}
    return {((1 << d)-1) << (s+r+12*k) for k in range(count)}


def graph_play(s, n, expected):
    """Use only labeled edges and common endpoints for the minimax check."""
    masks = legal_cuts(s, n)
    moves = 0

    @cache
    def play(left):
        nonlocal moves
        options = set()
        for mask in masks:
            if mask & left == mask:
                moves += 1
                options.add(play(left ^ mask))
        return mex(options)

    full = (1 << (s+n))-1
    x = play(full)
    assert x == expected and loses(s, n) == (x == 0)
    good = {m for m in masks if play(full ^ m) == 0}
    if s <= 7:
        families = list(cuts(s, n))
        assert good == set().union(*(expand(s, f) for f in families))
        assert len(good) == sum(f[-1] for f in families)
    move = winning_move(s, n)
    if good:
        assert move and expand(s, (*move, 1)) <= good
    else:
        assert move is None
    count = play.cache_info().currsize
    play.cache_clear()
    return count, moves


def reassemble(s, n, removed):
    """Read the sizes of the actual components left by deleting labeled edges."""
    spokes = s - (removed & ((1 << s)-1)).bit_count()
    pieces = bin((1 << n) | (removed >> s))[3:][::-1].split("1")
    z = value(spokes, len(pieces[0]))
    for part in pieces[1:]:
        z ^= value(0, len(part))
    return z


def puzzle():
    for n in (34, 43, 46, 58, 70, 82, 94, 106, 118, 130, 286, 298, 382, 600):
        legal = legal_cuts(6, n)
        good = {m for m in legal if not reassemble(6, n, m)}
        assert len(legal) == 127 + 2 * (n-1)
        if n == 58:
            assert good == {64 + 2**i + 2**j for i, j in combinations(range(6), 2)}
            assert len(good) == 15 and len(legal) == 241
        if n % 12 == 10 and n != 58:
            assert not good
        assert good == set().union(*(expand(6, f) for f in cuts(6, n)))
    print("At 58 exactly 15 of 241 labeled moves win.")


def exact(row, p):
    """Least period and onset once the common period p is established."""
    cycle = row[-p:]
    d = next(i for i in range(1, p+1) if p % i == 0 and cycle[i:] == cycle[:-i])
    a = next((i+1 for i in range(len(row)-d-1, -1, -1) if row[i] != row[i+d]), 0)
    return d, a, min(row), max(row)


def check_small(data):
    # Reconstruct all of the packed input used for the kernel computation.
    source = (HERE / "lean" / "Data.lean").read_text(encoding="utf-8")
    packed = {int(s): int(w, 16) for s, w in re.findall(r"\| (\d+) => 0x([0-9a-f]+)", source)}
    assert set(packed) == set(range(8))
    for s in range(8):
        row = data[s]
        t = 298 if s else 83
        assert sum(x << (6*i) for i, x in enumerate(row[:t])) == packed[s]
        assert all((x == 0) == loses(s, n) and x == value(s, n)
                   for n, x in enumerate(row))
        for n in (0, 1, 2, 46, 58, 70, 286, 297, 298, 382, 420, 599, 632):
            legal = legal_cuts(s, n)
            good = {m for m in legal if not reassemble(s, n, m)}
            moves = list(cuts(s, n))
            assert good == set().union(*(expand(s, f) for f in moves))
            assert len(good) == sum(f[-1] for f in moves)
    for n in (0, 10**20, 10**20+6, 10**100+1):
        for s in range(8):
            assert bool(list(cuts(s, n))) != loses(s, n)
            assert bool(winning_move(s, n)) != loses(s, n)
        assert winning_move(10**40, n) == ("center", value(0, n-1) if n else 0, int(n>0))
    print("Lean input, winner test, winning cuts and long-length queries passed.")


def check_periods(data):
    p = 48
    n = len(data[0])-1
    # Direct recurrence to n. If all shifts agree up to n with the
    # margin below, the lift proof forces agreement for all later times.
    assert data[0][71:-12] == data[0][83:]
    assert n >= 2*71+2*12+2 and max(data[0]) == 8
    assert all(row[498:-p] == row[498+p:] for row in data)
    assert n >= 498+71+2*p+2
    stats = [exact(row, p) for row in data]
    assert [r[0] for r in stats] == [12]*76+[48]
    assert stats[76][:2] == (48, 498)
    print("Full values repeat with least period 12 at 0 through 75 spokes and 48 at 76.")
    saved = HERE / "periods.txt"
    lines = saved.read_text(encoding="ascii").splitlines()
    assert lines[0].split() == ["spokes", "period", "onset", "minimum", "maximum"]
    table = [tuple(map(int, line.split())) for line in lines[1:]]
    assert len(table) == 4097
    for s, row in enumerate(stats):
        assert table[s] == (s, *row)
    # Check the format and reported extrema. cross.cpp checks all the recurrences.
    for i, (s, period, onset, lo, hi) in enumerate(table):
        assert i == s and period > 0 and period % 12 == 0 and 23040 % period == 0
        assert 0 <= onset <= 354740 and s // 16 * 16 <= lo <= s <= hi
    assert max(table, key=lambda row: row[1])[:2] == (3116, 23040)
    assert max(table, key=lambda row: row[2])[2] == 354740
    print("Table size, column constraints and reported extrema passed through 4,096 spokes.")


def main():
    if not __debug__:
        raise SystemExit("Use Python without -O")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true", help="direct play with up to 12 edges")
    args = parser.parse_args()
    data = rows(76, 667)
    check_periods(data)
    check_small(data)
    puzzle()
    games = positions = moves = 0
    for total in range(13 if args.full else 10):
        for s in range(total+1):
            n = total-s
            p, m = graph_play(s, n, data[s][n])
            games += 1
            positions += p
            moves += m
    print(f"Graph check passed on {games} games, {positions:,} states, {moves:,} moves.")


if __name__ == "__main__":
    main()
