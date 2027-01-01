"""Check a family of counterexamples and all branches of the 16-unit game."""

from functools import cache
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path

RULES = Path(__file__).resolve().parents[1] / "winner-thresholds" / "verify.py"
spec = spec_from_file_location("uniform_game", RULES)
game = module_from_spec(spec)
spec.loader.exec_module(game)


def tree(n, c, k, d):
    """Compute all forcing teams. Return one-based team numbers."""
    t = c + d
    @cache
    def solve(x, turn):
        children = [solve(y, turn+1) for _, y in game.moves(x, c, k)]
        if not children:
            return {1 + (turn-1)//d % t}
        winners = set()
        for team in range(1, t+1):
            quantify = any if team == 1 + turn//d % t else all
            if quantify(team in child for child in children):
                winners.add(team)
        return winners
    ans = solve((n,), 0)
    solve.cache_clear()
    return ans


def forced(n, c, k, d, steps, winner):
    assert n >= 2*d*d + 4*d and d >= 2
    x = (n,)
    for _ in range(steps):
        ((move, x),) = list(game.moves(x, c, k))
        assert move == ("S", 0)
    assert not list(game.moves(x, c, k))
    assert tree(n, c, k, d) == {winner}


def all_replies():
    for k in range(2, 8):
        assert tree(16, 2, k, 2) == {3}
        boards = {(16,)}
        for _ in range(4):
            assert all(list(game.moves(x, 2, k)) for x in boards)
            boards = {y for x in boards for _, y in game.moves(x, 2, k)}
        assert boards == {(4, 1, 1), (4, 4), (7, 0, 1)}
        for x in boards:
            for move in { (4, 1, 1): [("S", 0)], (4, 4): [("C", 1)],
                          (7, 0, 1): [("S", 0), ("S", 0)] }[x]:
                x = dict(game.moves(x, 2, k))[move]
            assert x == (1, 2, 1)
            assert not list(game.moves(x, 2, k))


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    for k in range(1, 8):
        forced(16, 4, k, 2, 3, 2)
        for d in range(2, 22):
            for extra in (0, 1, 17, 100):
                c = 2*d + 3 + extra
                forced(d*(c+1), c, k, d, d, 1)
    all_replies()
    print("Verified 560 forced families' instances and both 16-unit examples.")
    print("After four turns Team 3 wins from all three possible boards.")


if __name__ == "__main__":
    main()
