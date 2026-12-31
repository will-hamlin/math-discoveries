"""Check the two local identities and compare the prediction with labelled play.

Only Python's standard library is needed. The induction and the finite
reduction for arbitrary pile sizes are in the Lean files.
"""
import re
from itertools import accumulate, combinations, combinations_with_replacement
from pathlib import Path

from book import book, loses

HERE = Path(__file__).resolve().parent
BITS = int(re.search(r"def data : Nat := (0x[\da-f]+)",
                     (HERE / "lean/Tail.lean").read_text(encoding="utf-8"))[1], 16)


def rule(a, b, c, d, h):
    """Losing test for remainders 0 and 1. Here subtraction is signed."""
    q = 2*a + b - d
    x = q - 3*a
    f = q - (3 if a % 2 and not b % 2 else 0)
    if h == 0 or 2*h <= x:
        gate = h % 2 == 0
    elif x > 0:
        gate = x % 4 == 1
    else:
        gate = f % 6 == 1
    if f > 0 and f % 2 and gate:
        return (a+c) % 2 == 1
    return (a | b | c) % 2 == 0


def tail(a, b, c, d, h):
    """Remainder 2, only in the slice a <= 8 and q <= 16."""
    q = 2*a + b - d
    assert a <= 8 and q <= 16 and (q+h) % 3 == 2
    if q <= 0:
        return (a | b | c) % 2 == 0
    m = min(b, d)
    if m >= 2:
        m = 2 + m % 2
    center = 0 if not c else 2 - c % 2
    pos = (((a*16 + q-1)*4+m)*3+center)*5+min(4, (h+2)//3)
    return bool((BITS >> pos) & 1)


def gaps(x):
    return tuple(b-a for a, b in zip(x, x[1:]))


def predict(x):
    """Sorted six piles. An uncovered board gets no prediction."""
    a, b, c, d, h = gaps(x)
    if sum(x) % 3 != 2:
        return rule(a, b, c, d, h)
    if a <= 8 and 2*a+b-d <= 16:
        return tail(a, b, c, d, h)
    return None


def options(x):
    for move in combinations([i for i, v in enumerate(x) if v], 3):
        yield move, tuple(sorted(v-(i in move) for i, v in enumerate(x)))


def local(g, predictor):
    x = (0,) + tuple(accumulate(g))
    return predictor(*g) == (not any(
        predictor(*gaps(y)) for _, y in options(x)))


def boxes():
    checked = [0, 0, 0]
    for a in range(12):
        for b in range(33):
            for d in range(2*a+b+10 if b <= 2 else 3):
                if a >= 3 and b >= 3 and 2*a+b-d >= 13:
                    continue
                for h in range(24):
                    if h >= 8 and (b >= 21 or b+16 <= a+d+2*h):
                        continue
                    r = (2*a+b-d+h) % 3
                    if r < 2:
                        for c in range(3):
                            g = (a,b,c,d,h)
                            assert local(g, rule), g
                            checked[r] += 1
    for a in range(9):
        for b in range(21):
            for d in range(2*a+b+4 if b <= 4 else 5):
                q = 2*a+b-d
                if q <= 16:
                    for h in range((2-q) % 3, 14, 3):
                        for c in range(4):
                            g = (a,b,c,d,h)
                            assert local(g, tail), g
                            checked[2] += 1
    assert checked[:2] == [9639, 9570]
    print("Local identities by residue:", checked)


def direct():
    checked = [0]*3
    for x in combinations_with_replacement(range(16), 6):
        result = predict(x)
        if result is not None:
            assert result == loses(x), x
            checked[sum(x) % 3] += 1
    print("Sorted boards checked against literal play, largest at most 15:", checked)


def bounded(n, total, lower=0):
    if not n:
        yield ()
        return
    for v in range(lower, total//n + 1):
        for t in bounded(n-1, total-v, v):
            yield (v,) + t


def challenge():
    # The leading zero can be omitted in this part.
    different = []
    count = [0]*3
    for x in bounded(5, 38):
        count[sum(x) % 3] += 1
        if loses(x) != loses(x[:2] + tuple(v+2 for v in x[2:])):
            different.append(x)
    assert different == [(7,7,7,7,10)], different
    print("Reduced boards through total 38:", count, "unique exception:", different)
    assert loses((1,8,8,8,8,11))
    for k in range(6):
        x = (1,8,8,10+2*k,10+2*k,13+2*k)
        moves = list(options(x))
        assert len(moves) == 20 and len(set(y for _,y in moves)) == 10
        good = [(m,y) for m,y in moves if loses(y)]
        reply = (1,7,8,9+2*k,9+2*k,13+2*k)
        assert good == [((1,3,4),reply), ((2,3,4),reply)]
    print("The only winning labelled openings in six tests are BDE and CDE.")


def probes():
    for j, abc in enumerate([[(1,1,0)], [(2,0,0), (1,5,0)], [(1,0,1)]]):
        for v in (0,2):
            for w in (0,2):
                accepted = []
                for t in range(13):
                    def same(a,b,c):
                        x = tuple(accumulate((0,a,b,c,0,0)))
                        y = tuple(accumulate((0,a,b+v,c+w,v,t)))
                        assert sum(x) % 3 == j
                        return loses(x) == loses(y)
                    if all(same(*z) for z in abc):
                        accepted.append(t)
                assert accepted == ([0,2] if j == 1 else [0]), (j,v,w,accepted)
    print("The four probes give the asserted final gaps.")


def main():
    if not __debug__:
        raise SystemExit("Run this script without -O")
    assert BITS == book()
    print("Rebuilt the 8,640-bit lookup from legal moves.")
    boxes()
    direct()
    challenge()
    probes()


if __name__ == "__main__":
    main()
