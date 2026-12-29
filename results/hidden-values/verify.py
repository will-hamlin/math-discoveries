"""Direct play, the one-letter changes and small incidence matrices. Python 3.10+."""

import argparse
from collections import Counter
from itertools import combinations, product
from pathlib import Path
import sys
import subprocess

import cards

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "tree-values"))
import literal


def direct(rows):
    """Evaluate every turn. Compress only the identities of already exposed bonuses.

    Table index p is the set of original cards taken. The second index c
    counts bonuses taken. A selection of new originals can simultaneously
    take any number of OLD exposed bonuses.
    """
    n = len(rows)
    keys = {x: 1 << i for i, x in enumerate(set().union(*rows))}
    masks = [sum(keys[x] for x in row) for row in rows]
    full = (1 << n) - 1
    shown = [0] * (1 << n)
    for p in range(1, full + 1):
        shown[p] = shown[p & (p - 1)] | masks[(p & -p).bit_length() - 1]
    table = [None] * (1 << n)
    for p in range(full, -1, -1):
        b = shown[p].bit_count()
        options = [0] * (b + 1)
        for sub in literal.subsets(full ^ p):
            row = table[p | sub]
            reachable = 0
            for c in range(b, -1, -1):
                reachable |= 1 << row[c]
                options[c] |= reachable
        # A turn can also take only bonuses.
        more = 0
        g = [0] * (b + 1)
        for c in range(b, -1, -1):
            present = options[c] | more
            g[c] = ((present + 1) & ~present).bit_length() - 1
            more |= 1 << g[c]
        table[p] = g
    return [row[0] for row in table]


def explicit(rows):
    """No compression. Every reachable set, including every individual bonus."""
    ids = {x: i+1+len(rows) for i, x in enumerate(set().union(*rows))}
    edges = [(0, i+1) for i in range(len(rows))]
    edges.extend((i+1, ids[x]) for i, row in enumerate(rows) for x in row)
    g = literal.graph(1+len(rows)+len(ids), edges)
    values = {}
    for p in range((1 << len(g))-1, 0, -2):
        values[p] = literal.mex({values[q] for q in literal.transitions(g, p)})
    return [values[1 | x << 1] for x in range(1 << len(rows))]


def predictions(rows, r):
    take, free_count, groups = cards.classify(rows, r)
    winners = {-take} if take else set()
    if free_count:
        plain = [i for i, row in enumerate(rows) if not row]
        groups.extend(combinations(plain, free_count))
    for ids in groups:
        v = sum(1 << i for i in ids)
        assert v and v not in winners
        winners.add(v)
    return winners


def test(rows, r, strict=False):
    vector = direct(rows)
    if strict:
        assert vector == explicit(rows)
    expected = {i for i in range(1, len(vector)) if vector[i] == r}
    if vector[0] < r:
        expected.add(vector[0]-r)
    g = cards.grundy(rows, r)
    assert g is None or g == vector[0], (rows, r, g, vector[0])
    assert predictions(rows, r) == expected, (rows, r, expected)
    assert bool(expected) == (vector[0] != r)
    return vector[0], expected


def edited_value(m, t, j):
    """Closed form proved separately in EDITS.md. Indices are zero-based."""
    if t >= j:
        return m + 1 + m if m <= 1 else 1 + (m - 2) % 2
    if t % 2 == 0:
        return 1
    if t > 1 or m == 3:
        return 2
    return 4 if m % 3 == 0 else 3


def records(program):
    text = (HERE / "edits.txt").read_text(encoding="ascii")
    parsed = [tuple(map(int, line.split())) for line in text.splitlines()]
    if program:
        output = subprocess.check_output([str(program.resolve())], text=True)
        assert output.split() == text.split()
    assert len(parsed) == 65
    assert sum(row[5] for row in parsed) == 11185454
    assert sum(row[6] for row in parsed) == 5419345681
    assert {row[:2] for row in parsed} == {(-1,-1)} | {
        (i,j) for i in range(9) for j in range(9) if j != i and j+1 != i}
    for t, j, g, count, only, positions, moves in parsed:
        assert 0 < positions < (1 << 19) and positions < moves
        assert g == edited_value(9, t, j)
        assert (count, only) == ((0,0) if g == 1 else (1,3))
    print("65 C++ records checked.", "Live recomputation matches." if program else "Using saved file.")
    return {row[:2]: row[2] for row in parsed}


def edited(full, program):
    saved = records(program)
    v, w = test(cards.deck(9), 1)
    assert v == 2 and w == {3}
    assert test(cards.deck(9, (6, 7)), 1) == (1, set())
    print("10 cards, 1,024 moves. Only blank and A win. After adding H, none win.", flush=True)
    tally = Counter()
    changed = []
    for i, entry in enumerate(cards.deck(9)[1:]):
        for j in range(9):
            if j in entry:
                continue
            rows = cards.deck(9, (i, j))
            assert len(cards.erase(rows)) == (i if j > i else 9)
            if full:
                g, wins = test(rows, 1)
                assert saved[i,j] == g
                tally[g] += 1
            else:
                wins = predictions(rows, 1)
            assert wins == (set() if i < j and i % 2 == 0 else {3})
            if not wins:
                changed.append((i, j))
    assert len(changed) == 20
    if full:
        assert tally == {1:20, 2:37, 4:7}
        print("All 64 altered decks by direct play. Value counts", dict(sorted(tally.items())))
    for m in range(1, 51 if full else 11):
        seen = 0
        total = 0
        orig = cards.deck(m)
        for i, entry in enumerate(orig[1:]):
            for j in range(m):
                if j in entry:
                    continue
                rows = cards.deck(m, (i, j))
                count = len(cards.erase(rows))
                assert count == (i if i < j else m)
                total += 1
                seen += (count - m) % 2
        assert seen == cards.flips(m) and total == (m-1)**2
    if full:
        checked = 0
        for size in range(1, 9):
            for t in range(size):
                for j in range(size):
                    if j == t or j + 1 == t:
                        continue
                    assert direct(cards.deck(size, (t, j)))[0] == edited_value(size, t, j)
                    checked += 1
        print("All", checked, "smaller single-letter edits match the value formula.")
    print("Single-letter formula checked by erasure through size", m, flush=True)


def small(full):
    tally = Counter()
    # Every mask in each slot, including the empty mask. Unnamed bonuses
    # are absent, since they can never be reached.
    for r, n, m in ([(1,4,4),(2,4,3),(3,3,3)] if full else [(1,3,3),(2,3,2),(3,2,2)]):
        pool = [{(j, k) for j in range(m) if mask >> j & 1 for k in range(r)}
                for mask in range(1 << m)]
        for rows in product(pool, repeat=n):
            v, _ = test(rows, r, n <= 3 and m*r <= 4)
            tally[r] += 1
            if cards.grundy(rows, r) is not None:
                tally["certified"] += 1
            else:
                assert v > r
    print("All incidence matrices, including repeated and blank labels", dict(tally), flush=True)


def boundaries(full):
    count = 0
    for m in range(1, 7 if full else 4):
        for r in range(1, 5):
            path = cards.deck(m)[1:]
            for blanks in range(0, min(11-m, 3*r+2)):
                rows = [{(x, k) for x in row for k in range(r)} for row in path]
                rows += [set()] * blanks
                v, _ = test(rows, r)
                assert cards.grundy(rows, r) == v
                count += 1
    assert cards.balance_example() == [9, 1037]
    print("Exact values on", count, "grouped chains. Blank-card jump verified.")


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--full", action="store_true")
    cli.add_argument("--direct", type=Path, help="also rebuild the 65 census rows with direct.cpp")
    args = cli.parse_args()
    edited(args.full, args.direct)
    small(args.full)
    boundaries(args.full)


if __name__ == "__main__":
    main()
