"""Solve Blue Pins, ordinary Kayles, and the marked exchange variant."""
import argparse
from dataclasses import dataclass
from functools import reduce
from operator import xor

BLUE = (0, 6, 8, 30, 36)
OFFERS = (83, 89, 91, 113, 119)


def mex(values):
    used = set(values)
    result = 0
    while result in used:
        result += 1
    return result


def initial():
    ordinary, colored = [], []
    for n in range(240):
        ordinary.append(mex(ordinary[i] ^ ordinary[n-i-d]
                            for d in (1, 2) for i in range(n-d+1)))
        colored.append(mex(colored[i] ^ ordinary[n-i-d]
                           for d in (1, 2) for i in range(n-d+1) if i % 120 in BLUE))
    return ordinary[:83], colored


PATH, FIRST = initial()


def kayles(n):
    return PATH[n if n < 71 else 71 + (n-71) % 12]


def painted(n):
    b, r = divmod(n, 240)
    if not b or n % 6 in (0, 2):
        return 16*b + FIRST[r]
    return 0 if n % 6 == 1 else 4


def marked(n):
    return 16 + painted(n-83) if n % 120 in OFFERS else kayles(n)


VALUES = {"blue": painted, "plain": kayles, "marked": marked, "heap": int}


@dataclass(frozen=True)
class Move:
    # cut: first is a one-based pin number. Otherwise it is the new pile size.
    action: str
    first: int
    width: int = 0
    step: int = 0
    count: int = 1

    def __str__(self):
        if self.action != "cut":
            return f"{self.action} to a pile of {self.first}"
        if self.count > 1:
            return (f"remove {self.width} starting at pin {self.first} + {self.step}k "
                    f"for k = 0 to {self.count-1}")
        if self.width == 1:
            return f"remove pin {self.first}"
        return f"remove pins {self.first} and {self.first+1}"


def blue_cuts(n, target, shift=0):
    """Only one pair of blocks can supply the requested value."""
    start = 240 * (target // 16)
    for b in (start, start + 120):
        for a in BLUE:
            i = b+a
            for d in (1, 2):
                j = n-i-d
                if j >= 0 and painted(i) ^ kayles(j) == target:
                    yield Move("cut", shift+i+1, d)


def plain_cuts(n, target, restricted=False):
    """Both pieces of at least 71 pins can be handled by residue classes."""
    if target >= 16:
        return
    p = 120 if restricted else 12

    def works(i, m):
        return ((not restricted or i % 120 not in OFFERS)
                and kayles(i) ^ kayles(m-i) == target)

    for d in (1, 2):
        m = n-d
        for i in range(min(71, m+1)):
            if works(i, m):
                yield Move("cut", i+1, d)
        for i in range(71, min(71+p, m-70)):
            if works(i, m):
                yield Move("cut", i+1, d, p, 1+(m-71-i)//p)
        for i in range(max(71, m-70), m+1):
            if works(i, m):
                yield Move("cut", i+1, d)


def options(kind, n, target):
    """Generate exactly the moves that change this component to target."""
    if kind == "heap":
        if target < n:
            yield Move("reduce", target)
    elif kind == "blue":
        yield from blue_cuts(n, target)
    elif kind == "plain":
        yield from plain_cuts(n, target)
    elif kind == "marked":
        if target < 16:
            if n % 120 in OFFERS:
                yield Move("exchange", target)
            yield from plain_cuts(n, target, restricted=True)
        else:
            yield from blue_cuts(n-83, target-16, shift=83)
    else:
        raise ValueError(kind)


def solve(components):
    """Return the value and all winning moves, numbered from component one."""
    if any(n < 0 for _, n in components):
        raise ValueError("Lengths must be nonnegative")
    values = [VALUES[k](n) for k, n in components]
    total = reduce(xor, values, 0)
    moves = [(t, move)
             for t, ((k, n), v) in enumerate(zip(components, values), 1)
             for move in options(k, n, total ^ v)]
    return total, moves


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("blue", type=int, nargs="*", help="painted row lengths")
    p.add_argument("--plain", type=int, nargs="+", default=[], help="ordinary row lengths")
    p.add_argument("--marked", type=int, nargs="+", default=[], help="exchange row lengths")
    p.add_argument("--heap", type=int, nargs="+", default=[], help="Nim pile sizes")
    args = p.parse_args()
    rows = [(k, n) for k in VALUES for n in getattr(args, k)]
    if not rows or any(n < 0 for k, n in rows):
        p.error("Give one or more nonnegative lengths")
    for t, (k, n) in enumerate(rows, 1):
        print(f"{t}. {k} {n:,} has value {VALUES[k](n):,}.")
    value, moves = solve(rows)
    print(f"Total value {value:,}. Player {1 if value else 2} wins.")
    print(f"Winning moves: {sum(move.count for _, move in moves):,}.")
    for t, move in moves:
        print(f"  Component {t}: {move}.")


if __name__ == "__main__":
    main()
