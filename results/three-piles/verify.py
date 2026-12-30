"""Independent checks for the three-pile formula and the six-coin challenge."""
import argparse
from itertools import combinations_with_replacement, permutations, product
from random import Random

from piles import value, winning


def moves(state):
    """Enumerate legal successors by their sizes, without sorting or using the formula."""
    for nxt in product(*(range(max(0, x-1), x+1) for x in state)):
        if nxt != state:
            yield nxt


def mex(values):
    seen = set(values)
    n = 0
    while n in seen:
        n += 1
    return n


def literal(limit):
    # All labeled positions. Lexicographic order puts every follower first.
    labels = {}
    for xyz in product(range(limit+1), repeat=3):
        result = mex(labels[r] for r in moves(xyz))
        assert result == value(*xyz), (xyz, result, value(*xyz))
        labels[xyz] = result
    print(f"Direct play matched on {len(labels):,} labeled positions.")


def bank_check(limit):
    # Independent win/loss recursion including the separate bank as a fourth coordinate.
    loss = {}
    for abc in product(range(limit+1), repeat=3):
        for bank in range(10):
            wins = {bank-j for j in range(bank) if loss[abc, j]}
            for xyz in moves(abc):
                if loss[xyz, bank]:
                    wins.add("".join(q for q, x, y in zip("ABC", abc, xyz) if x != y))
            loss[abc, bank] = not wins
            assert set(winning(*abc, bank)) == wins, (abc, bank, wins)
            assert loss[abc, bank] == (value(*abc) == bank)
    print(f"All winning moves matched on {len(loss):,} games with a bank.")


def small_box():
    count = 0
    for a, b, c in combinations_with_replacement(range(27), 3):
        k = value(a, b, c)
        assert k == mex(value(*q) for q in moves((a, b, c)))
        assert (k == 7) == (a % 2 == 1 and b % 2 == c % 2 == 0 and c > a+b)
        assert (k == 6) == (a % 2 == c % 2 == 1 and b % 2 == 0 and c >= a+b)
        count += 1
    assert count == 3654
    print("All 3,654 local mex checks and both upper labels passed.")


def boundaries():
    rng = Random(20261230)
    checked = 0
    for bits in (5, 50, 200, 1000):
        for _ in range(70):
            x = rng.getrandbits(bits)
            y = x+rng.choice([0, 1, 2, x//3, rng.getrandbits(bits)])
            for corner in (y, x+y, 3*x-y):
                for shift in range(-6, 7):
                    z = max(y, corner+shift)
                    p = (x, y, z)
                    g = value(*p)
                    assert g == mex(value(*q) for q in moves(p))
                    assert all(value(*t) == g for t in permutations(p))
                    checked += 1
    print(f"Boundary and permutation checks passed on {checked:,} triples up to 1,000-bit inputs.")


def puzzle():
    for a, b in [(1, 2), (3, 4), (5, 8), (10**100+1, 2*10**100)]:
        assert [value(a, b, a+b+d) for d in (-1, 0, 1)] == [1, 6, 7]
        assert [winning(a, b, a+b+d, 6) for d in (-1, 0, 1)] == [[5], [], ["C"]]
    assert [value(2, 3, 3), value(1, 1, 1), value(3, 3, 6)] == [4, 3, 5]
    print("Take five coins, no win, take one counter from C.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true", help="extend the independent finite checks")
    args = parser.parse_args()
    small_box()
    literal(70 if args.full else 26)
    bank_check(16 if args.full else 8)
    boundaries()
    puzzle()
