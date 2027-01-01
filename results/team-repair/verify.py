"""Check corrected team bounds by exhaustive game trees and the two paths directly."""

from functools import cache
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path

RULES = Path(__file__).resolve().parents[1] / "winner-thresholds" / "verify.py"
spec = spec_from_file_location("uniform_game", RULES)
game = module_from_spec(spec)
spec.loader.exec_module(game)


def bound(c, t, d):
    if min(c, d) < 1 or t < c + 2:
        raise ValueError("Need positive c, d and at least c+2 teams")
    b = c + 1
    return d*b*((d+2)*b + d if t == c + 2 else 2*b + 1)


def solve(c, k, t, d):
    @cache
    def f(x, s):
        children = [f(y, (s+1) % (t*d)) for _, y in game.moves(x, c, k)]
        if not children:
            return (s-1) % (t*d) // d
        if s//d in children:
            return s//d
        return children[0] if len(set(children)) == 1 else None
    return f


def paths(c, k, d, surplus):
    b = c + 1
    m = d*b - surplus
    start = (m*b, surplus, 2, 1)
    def apply(steps):
        at = start
        for move in steps:
            at = dict(game.moves(at, c, k))[move]
        return at
    full = [("S", 0)]*m + [("S", 1)]*d
    short = [("S", 0)]*(m-d) + [("C", 1)]*d
    assert len(full) - len(short) == d
    assert apply(full) == apply(short)


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    count = 0
    for c in range(1, 7):
        for k in range(1, 5):
            for d in range(1, 9):
                for surplus in range(d+1):
                    paths(c, k, d, surplus)
                    count += 1
    states = checks = 0
    for c, t, d in [(1,3,2), (1,4,3), (2,4,2), (2,5,3),
                    (3,5,2), (3,6,3), (3,6,1), (2,6,2)]:
        for k in (1, 2, 3):
            f = solve(c, k, t, d)
            n = bound(c, t, d)
            for extra in (0, 1):
                assert f((n+extra,), 0) is None, (c, k, t, d, n+extra)
                checks += 1
            if (c,t,d) == (2,4,2) and k >= 2:
                assert f((16,), 0) == 2
            states += f.cache_info().currsize
            f.cache_clear()
    print(count, "pairs of paths and", checks, "starts at or above the new bound.")
    print(states, "game states checked. No forcing team at the tested bounds.")


if __name__ == "__main__":
    main()
