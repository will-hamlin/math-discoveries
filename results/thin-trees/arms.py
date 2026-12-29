"""Which arms should you play? One step on every chosen arm, or take coins."""
from functools import cache
from itertools import product
import argparse


def steps(row):
    for picked in product(*((0, 1) if i else (0,) for i in row)):
        if any(picked):
            yield picked, tuple(a-b for a, b in zip(row, picked))


@cache
def number(row):
    """Input is sorted and omits empty arms."""
    options = {value(q) for _, q in steps(row)}
    v = 0
    while v in options:
        v += 1
    return v


def value(row):
    return number(tuple(sorted(x for x in row if x)))


def menu(d):
    row = tuple(1 << i for i in range(d))
    scores = sorted((value(q), "".join(chr(65+i) for i, b in enumerate(pick) if b))
                    for pick, q in steps(row))
    return scores


def winning(row, coins):
    for picked, q in steps(row):
        if value(q) == coins:
            yield "mark "+"".join(chr(65+i) for i, b in enumerate(picked) if b)
    if coins > value(row):
        n = coins-value(row)
        yield f"take {n} coin"+("s" if n != 1 else "")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("arms", type=int, nargs="?", choices=range(1, 7), default=3)
    p.add_argument("--coins", type=int)
    p.add_argument("--left", type=int, nargs="+", help="current lengths from A onward")
    p.add_argument("--theorem", type=int, metavar="D", help="count only, for any D from 1 to 10000")
    a = p.parse_args()
    if a.theorem is not None:
        if not (1 <= a.theorem <= 10000):
            p.error("Choose 1 through 10000 for a count")
        print("Value and number of legal dot moves:", 2**a.theorem-1)
        return
    if a.left is not None:
        if len(a.left) > 6 or any(not 0 <= x <= 1 << i for i, x in enumerate(a.left)):
            p.error("Use up to six lengths, each between zero and the original length")
        if a.coins is None or a.coins < 0:
            p.error("Give the nonnegative coin count with --coins")
        print("Current value", value(a.left))
        print(", ".join(winning(a.left, a.coins)) or "No winning move.")
        return
    d = a.arms
    print("Arms from A onward:", *(1 << i for i in range(d)))
    if a.coins is not None and a.coins < 0:
        p.error("Coins must be nonnegative")
    for score, move in menu(d):
        if a.coins is None or a.coins == score:
            print(score, "coins: mark", move)
    if a.coins == 2**d-1:
        print("Balanced position. The first player loses with best play.")
    if a.coins is not None and a.coins >= 2**d:
        n = a.coins-(2**d-1)
        print(f"Take {n} coin"+("s" if n != 1 else "")+".")


if __name__ == "__main__":
    main()
