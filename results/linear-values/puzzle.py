"""The six-dot pencil puzzle. Analyze all pairs of coin count and extra edge."""
from functools import cache
from itertools import combinations
from collections import Counter
import argparse

DOTS = "ABCDEF"
OLD = ("AB", "AC", "AD", "CE", "DF")
LINES = tuple(x+y for x,y in combinations(DOTS,2) if x+y not in OLD)


def board(edge):
    pairs = OLD + (edge,)
    neighbors = {a: set() for a in DOTS}
    for a,b in pairs:
        neighbors[a].add(b)
        neighbors[b].add(a)

    @cache
    def moves(p):
        if not p:
            return tuple(frozenset(x) for x in DOTS)
        ready = sorted(set.union(*(neighbors[x] for x in p))-p)
        return tuple(p.union(t) for n in range(1, len(ready)+1)
                     for t in combinations(ready,n))

    @cache
    def value(p):
        options = {value(q) for q in moves(p)}
        n = 0
        while n in options:
            n += 1
        return n

    @cache
    def loss(p,c):
        return not (any(loss(q,c) for q in moves(p)) or
                    any(loss(p,r) for r in range(c)))

    return moves, value, loss


def numeral(x):
    return "".join(sorted(x)) or "none"


def responses(edge, dots, coins):
    p = frozenset(dots)
    moves, _, loss = board(edge)
    return (["mark "+numeral(q-p) for q in moves(p) if loss(q,coins)] +
            [f"take {coins-r} coin(s)" for r in range(coins) if loss(p,r)])


def scores(edge):
    _, value, _ = board(edge)
    table = []
    for m in range(64):
        p = frozenset(c for i,c in enumerate(DOTS) if (m >> i) & 1)
        table.append(value(p))
    return table


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--line", choices=LINES, default="EF")
    parser.add_argument("--dots", default="", help="marked dots, e.g. ACD")
    parser.add_argument("--coins", default=3, type=int, choices=range(4))
    args = parser.parse_args()
    if any(c not in DOTS for c in args.dots) or len(args.dots)!=len(set(args.dots)):
        parser.error("Name each marked dot at most once, with letters A through F")
    print("Line   A B C D E F   Value")
    counts = Counter()
    for e in LINES:
        v = scores(e)
        print(f" {e}    " + " ".join(str(v[1<<i]) for i in range(6)) + f"     {v[0]}")
        counts[v[0]] += 1
    print("Winning lines for each coin count:", dict(sorted(counts.items())))
    print("Winning moves on", args.line, "with marks", args.dots or "none",
          "and coins", args.coins)
    print(", ".join(responses(args.line, args.dots, args.coins)) or "None")


if __name__ == "__main__":
    main()
