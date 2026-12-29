"""Winning cuts on two equal stars, one with an extra five-edge tail."""
import argparse
from math import comb


def bonus(s):
    """Extra value of the tail over the bare star."""
    return ((4, 2, 0, 2) if s < 8 else (5, 2, 0, 5))[s % 4]


def spokes(s):
    if s in (4, 8):
        return 4
    if s % 4 == 3 or s in (5, 9):
        return 2
    if s >= 13 and s % 4 <= 1:
        return 5
    return 0


def cuts(s):
    """Yield description, number of spokes, first tail edge, width and multiplicity."""
    d = spokes(s)
    if d:
        yield f"Cut any {d} short spokes.", d, 0, 0, comb(s, d)
    if s % 2:
        yield "Cut one short spoke and tail edge 1 together.", 1, 1, 1, s
    if s % 4 == 1:
        yield "Cut just tail edge 2.", 0, 2, 1, 1
    if s % 4 <= 1:
        yield "Cut just tail edge 3, the middle one.", 0, 3, 1, 1
    if s == 1:
        yield "Cut tail edges 4 and 5 together.", 0, 4, 2, 1


def total(s):
    return 3 * (1 << s) + 6


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("spokes", nargs="+", type=int, help="spokes on each star, excluding the tail")
    args = p.parse_args()
    for s in args.spokes:
        if s < 0:
            p.error("Use nonnegative spoke counts")
        choices = list(cuts(s))
        n = sum(row[-1] for row in choices)
        print(f"{s:,} short spokes on each side. Values {s+bonus(s):,} and {s:,}.")
        moves = f"{total(s):,}" if s < 1000 else f"3 * 2^{s} + 6"
        print(f"Player {1 if n else 2} wins. {n:,} winning moves out of {moves}.")
        if n:
            print("Play on the side with the extra tail.")
        for desc, _, _, _, count in choices:
            print(f"  {desc} ({count:,} {'way' if count==1 else 'ways'})")


if __name__ == "__main__":
    main()
