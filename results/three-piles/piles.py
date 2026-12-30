"""Exact Sprague-Grundy values and winning moves for three piles plus a bank.

One move either takes one counter from each of a nonempty selection of
piles, or takes any positive number of coins from the separate bank.
"""
import argparse


def value(a, b, c):
    """Any order, any nonnegative integer sizes. No table of smaller games."""
    a, b, c = sorted((a, b, c))
    if a < 0:
        raise ValueError("Piles must be nonnegative")
    i, j = c - b, b - a
    u, v = a + b - c, 3*a - b - c
    if u <= 0:
        base = ((0, 2), (6, 4))[a % 2][b % 2]
        flip = a == b and a >= 3 and a % 2
        return base + ((-u + int(flip)) % 2)

    odd_gap = j % 2
    if u % 4 == 1:
        if odd_gap:
            return 1
        if v > 1:
            return 2
        if v < 1:
            return 3
        if i % 2:
            return 2
        return 3 if u == 1 and i == 0 else 4
    if u % 4 == 3:
        return 1 if not odd_gap else 2 if v > 0 else 3
    if u % 4 == 0:
        if i % 2:
            return (4 if v > 0 else 5) - odd_gap
        return 0 if not odd_gap else 3 if v > 0 else 2
    if i % 2:
        return (3 if v > 0 else 4) + odd_gap
    if not odd_gap:
        return 0
    if v < 0:
        return 2
    if v in (0, 4) and (u, i) != (2, 0):
        return 5
    return 4


def replies(a, b, c):
    """Subsets in the original label order. Keep equal piles distinct."""
    for mask in range(1, 8):
        nxt = tuple(x-((mask >> i) & 1) for i, x in enumerate((a, b, c)))
        if min(nxt) >= 0:
            selected = "".join(letter for i, letter in enumerate("ABC") if mask >> i & 1)
            yield selected, nxt


def winning(a, b, c, bank):
    """List every winning action. A numeric answer is the number of bank coins to take."""
    if bank < 0:
        raise ValueError("Bank must be nonnegative")
    g = value(a, b, c)
    result = [bank-g] if bank > g else []
    result.extend(move for move, x in replies(a, b, c) if value(*x) == bank)
    return result


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("sizes", nargs=4, type=int, metavar="N", help="A B C and bank")
    args = cli.parse_args()
    a, b, c, bank = args.sizes
    print("Three-pile value:", value(a, b, c))
    wins = winning(a, b, c, bank)
    print("Winning moves:", ", ".join(
        f"take {w} from bank" if isinstance(w, int) else f"take one each from {w}"
        for w in wins) or "none")
