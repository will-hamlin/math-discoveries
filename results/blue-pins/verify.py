"""Check labeled pin play, all three mex recurrences and the winning cuts."""
import argparse
import re
from collections import defaultdict
from functools import cache
from itertools import product
from pathlib import Path

import blue

HERE = Path(__file__).resolve().parent


def gap(values):
    return next(x for x in range(len(values)+1) if x not in values)


def literal(limit, normal, colored):
    """Play with occupied and blue squares. No splitting or XOR is used."""
    moves = 0

    @cache
    def play(pins, ink):
        nonlocal moves
        values = {}
        picks = ink
        while picks:
            bit = picks & -picks
            picks -= bit
            run = 0
            cur = bit << 1
            while cur & pins:
                run |= cur
                cur <<= 1
            for take in (bit, bit | (bit << 1)):
                if pins & take == take:
                    moves += 1
                    values[take] = play(pins ^ take, (ink | run) & ~take)[0]
        return gap(set(values.values())), frozenset(k for k, v in values.items() if not v)

    for n in range(limit+1):
        start = (1 << n)-1
        painted = sum(1 << i for i in range(n) if i % 120 + 1 in (1, 7, 9, 31, 37))
        for color, kind, truth in [(start, "plain", normal), (painted, "blue", colored)]:
            v, good = play(start, color)
            result, choices = blue.solve([(kind, n)])
            assert v == result == truth[n]
            assert good == {((1 << d)-1) << (pin-1)
                            for _, pin, d in expand(m for _, m in choices)}
    print(f"Literal boards through {limit} pins: {play.cache_info().currsize:,} states "
          f"and {moves:,} moves.")
    play.cache_clear()


def expand(moves):
    result = set()
    for move in moves:
        assert move.count > 0
        for t in range(move.count):
            key = (move.action, move.first+t*move.step, move.width)
            assert key not in result
            result.add(key)
    return result


def brute(limit):
    # Pin numbers and offers written independently of the solver.
    normal, colored, marked = [], [], []
    for n in range(limit+1):
        p, b, g = defaultdict(set), defaultdict(set), defaultdict(set)
        if (n-83) % 120 in (0, 6, 8, 30, 36):
            for z in range(16):
                g[z].add(("exchange", z, 0))
        for i in range(n):
            for d in (1, 2):
                if i+d > n:
                    continue
                y = normal[n-i-d]
                move = ("cut", i+1, d)
                p[normal[i] ^ y].add(move)
                if i % 120 + 1 in (1, 7, 9, 31, 37):
                    b[colored[i] ^ y].add(move)
                g[marked[i] ^ y].add(move)
        for kind, table, sets in (("plain", normal, p), ("blue", colored, b),
                                  ("marked", marked, g)):
            v = gap(sets)
            assert blue.VALUES[kind](n) == v, (kind, n, v)
            table.append(v)
            targets = {0, v, v+1}
            if n <= 170 or n % 97 == 0 or n in (239, 240, 359, 360, limit):
                targets.update(sets)
            for t in targets:
                got = expand(blue.options(kind, n, t))
                assert got == sets.get(t, set()), (kind, n, t)
    print(f"All ordinary, painted and exchange values agree through {limit:,} pins.")
    return normal, colored, marked


def tables(k, f, g):
    source = (HERE/"lean"/"Colors.lean").read_text(encoding="utf-8")
    w = int(re.search(r"0x([0-9a-f]+) >>>", source).group(1), 16)
    assert w == sum(x << (5*i) for i, x in enumerate(f[:240]))
    assert max(k) == 8 and k[71:-12] == k[83:] and k[70] != k[82]
    assert [n for n, v in enumerate(f) if (v == 0) != (n % 6 == 1)][-1] == 67
    assert [n for n in range(len(f)-120)
            if f[n+120]-f[n] != (8 if n % 6 in (0, 2) else 0)][-1] == 107
    assert all(g[1:]) and g[0] == 0
    assert f[::120] == [8*t for t in range(len(f[::120]))]
    assert g[83::120] == [16+8*t for t in range(len(g[83::120]))]
    print("Table fields, block increments, onset witnesses and the exchange game passed.")


def puzzle(k, f):
    # Enumerate all physical choices on the long board. Use the verified
    # 120-step rule for the prefix and the 12-step rule for the suffix.
    n = 120000
    moves = defaultdict(list)
    for b in range(n//120):
        for t in (0, 6, 8, 30, 36):
            i = 120*b+t
            for d in [1, 2]:
                j = n-i-d
                v = (8*b+f[t]) ^ k[72+j%12]
                moves[v].append((i+1, d))
    assert sum(map(len, moves.values())) == 10000
    assert moves[0] == [(31, 2)]
    assert all(moves[8*t] == [(31+120*t, 2)] for t in range(1000))
    assert blue.solve([("blue", n)]) == (8000, [(1, blue.Move("cut", 31, 2))])
    assert blue.solve([("blue", 120), ("blue", 240)]) == (
        24, [(2, blue.Move("cut", 151, 2))])
    assert blue.solve([("blue", t) for t in (120, 240, 360)]) == (0, [])
    # A matching Nim move is forced for each winning row, even at long lengths.
    for ms in product((0, 1, 2, 3, 5, 7, 10**100+1), repeat=3):
        nim = ms[0] ^ ms[1] ^ ms[2]
        expect = [(i, blue.Move("cut", 120*(nim ^ x)+31, 2))
                  for i, x in enumerate(ms, 1) if nim ^ x < x]
        assert blue.solve([("blue", 120*m) for m in ms]) == (8*nim, expect)
    assert blue.solve([("blue", 30), ("plain", n-32)]) == (0, [])
    print("The sole winning move out of 10,000 takes pins 31 and 32.")
    print("All 343 three-row examples agree with the Nim rule.")


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--full", action="store_true", help="check longer rows and larger boards")
    args = p.parse_args()
    k, f, g = brute(2400 if args.full else 720)
    tables(k, f, g)
    literal(17 if args.full else 13, k, f)
    puzzle(k, f)


if __name__ == "__main__":
    main()
