"""Compare the player formula with universal and existential game-tree search."""

from functools import cache
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path

RULES = Path(__file__).resolve().parents[1] / "winner-thresholds" / "verify.py"
spec = spec_from_file_location("uniform_game", RULES)
game = module_from_spec(spec)
spec.loader.exec_module(game)


def parameters(c, k, p):
    if min(c, k) < 1 or p < c + 2:
        raise ValueError("Need positive c, k and p >= c+2")
    b = c + 1
    d = b*b - int(k == 1)
    beta = 0 if k == 1 else b - int(k == 2)
    span = b + beta if c == 1 else 2*b
    return b, d, span


def threshold(c, k, p):
    b, d, span = parameters(c, k, p)
    return 2*d + 2*b if c >= 2 and p == c + 2 else d + span


def seat(n, c, k, p):
    """Zero for the starter. None means nobody can force their own win."""
    b, d, span = parameters(c, k, p)
    if n < 0:
        raise ValueError("Negative number of units")
    if n < d:
        return (n//b - 1) % p
    if n < d + b:
        return c
    if n < d + span:
        return c + 1
    if c >= 2 and p == c + 2 and 2*d + b <= n < 2*d + 2*b:
        return c
    return None


def literal(c, k, p):
    @cache
    def solve(x):
        kids = [solve(y) for _, y in game.moves(x, c, k)]
        if not kids:
            return {p-1}
        won = set()
        for who in range(p):
            quantify = any if who == 0 else all
            if quantify((who-1) % p in child for child in kids):
                won.add(who)
        assert len(won) <= 1
        return won
    return solve


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    cases = states = games = 0
    for c in range(1, 9):
        b = c + 1
        for k in range(1, 6):
            for p in (c+2, c+3, 2*b+3):
                solve = literal(c, k, p)
                last = -1
                for n in range(3*b*b + 2*b + 1):
                    won = solve((n,))
                    if won:
                        last = n
                    who = seat(n, c, k, p)
                    assert won == (set() if who is None else {who}), (c, k, p, n, won, who)
                    cases += 1
                assert last + 1 == threshold(c, k, p)
                games += 1
                states += solve.cache_info().currsize
                solve.cache_clear()
    print(cases, "starts,", states, "states across", games, "games.")
    print("Every forcing seat and last exception verified.")
    for p in (4, 5):
        print(f"c=2, k=1, p={p} from n=8 to 22",
              [seat(n, 2, 1, p) for n in range(8, 23)])


if __name__ == "__main__":
    main()
