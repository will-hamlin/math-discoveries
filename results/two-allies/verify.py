"""Exhaust the finite prefix for two allies versus all other players."""

from functools import cache
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path

RULES = Path(__file__).resolve().parents[1] / "winner-thresholds" / "verify.py"
spec = spec_from_file_location("uniform_game", RULES)
game = module_from_spec(spec)
spec.loader.exec_module(game)


from itertools import combinations


def cutoff(k, p):
    if p < 6 or k < 1:
        raise ValueError("Need k >= 1, p >= 6")
    return (13 if p == 6 else 8) if k == 1 else 11 if k == 2 else 12


def check(k, top, low_p, high_p=None):
    # A schedule is encoded by its p and its two small-team seats.
    # Compute the maximum number of actual turns for these starts.
    @cache
    def children(x):
        return tuple(y for _, y in game.moves(x, 1, k))

    @cache
    def depth(x):
        return max((1 + depth(y) for y in children(x)), default=0)

    longest = max(depth((n,)) for n in range(2, top))
    # At p >= longest+2, no one moves twice, and even zero visible
    # members of the small team can be realized at longest+2.
    if high_p is None:
        high_p = max(longest + 2, low_p)
    configs = []
    for p in range(low_p, high_p+1):
        configs.extend((p, pair) for pair in combinations(range(p), 2))
    mine = [sum(1 << i for i, (p, pair) in enumerate(configs) if turn % p in pair)
            for turn in range(longest+1)]
    full = (1 << len(configs)) - 1

    @cache
    def can(x, turn):
        """One bit per seating where the small team can force a win."""
        kids = children(x)
        if not kids:
            assert turn > 0
            return mine[turn-1]
        some, every = 0, full
        for y in kids:
            m = can(y, turn+1)
            some |= m
            every &= m
        return every | (mine[turn] & some)

    played = [0, 0] + [can((n,), 0) for n in range(2, top)]
    by_p = {}
    for i, (p, seats) in enumerate(configs):
        last = next((n for n in range(top-1, 1, -1) if played[n] >> i & 1), -1)
        by_p[p] = max(last, by_p.get(p, -1))
    for p, last in by_p.items():
        assert last + 1 == cutoff(k, p), (k, p, top, last)
        seats = (2, 3) if k == 1 and p == 6 else (4, 5)
        assert played[last] >> configs.index((p, seats)) & 1
    count = can.cache_info().currsize
    can.cache_clear()
    depth.cache_clear()
    children.cache_clear()
    return len(configs)*(top-2), count, longest, high_p


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    total = nodes = 0
    high = 0
    # The ninth denomination is at least 55, so k >= 8 has identical
    # moves throughout the prefix with n < 38.
    for k in range(1, 9):
        for top, lo, hi in [(38, 6, 6), (32, 7, 7), (22, 8, None)]:
            n, states, turns, p = check(k, top, lo, hi)
            total += n
            nodes += states
            high = max(high, p)
    print(total, "start/seating pairs,", nodes, "board/turn pairs.")
    print("Checked all k and p by finite reduction. Largest p needed:", high)
    print("Sharp cutoffs for p=6 and p>=7 respectively")
    for k in (1, 2, 3):
        print(k, cutoff(k, 6), cutoff(k, 7))


if __name__ == "__main__":
    main()
