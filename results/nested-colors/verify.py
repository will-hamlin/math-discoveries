"""Check the nested color games directly from their moves. Standard library only."""

from fractions import Fraction
from itertools import accumulate, combinations, product
from math import ceil, floor
from pathlib import Path
import re


def require(ok, data):
    if not ok:
        raise ValueError(data)


def levels(board, limits):
    """Return floor and ceiling for every suffix. Limits are cumulative."""
    n = len(board)
    require(len(limits) == n and all(a < b for a, b in zip((0,)+limits, limits)), limits)
    quota = (0,) + limits
    stock = tuple(accumulate(board, initial=0))
    low, high = [0]*(n+1), [0]*(n+1)
    for i in reversed(range(n)):
        for j in range(i+1, n+1):
            m, c = stock[j]-stock[i], quota[j]-quota[i]
            low[i] = max(low[i], (m+low[j])//(c+1))
            high[i] = max(high[i], (m+high[j]+c)//(c+1))
    return low, high


def projection(board, limits):
    """Land on the integer level below a winning board, or leave a loss alone."""
    low, _ = levels(board, limits)
    quota = (0,) + limits
    stock = tuple(accumulate(board, initial=0))
    new = list(board)
    i = 0
    while i < len(board):
        r = low[i]

        def gain(j):
            return stock[j]-stock[i]+low[j]-r*(quota[j]-quota[i])

        j = max(range(i+1, len(board)+1), key=gain)
        needed, spare = gain(j)-r, 0
        for h in range(i, j):
            spare += quota[h+1]-quota[h]
            take = min(new[h], spare, needed)
            new[h] -= take
            spare -= take
            needed -= take
        require(needed == 0, (board, limits, i, j))
        i = j
    return tuple(new)


def partition_value(board, limits):
    """Exhaust all cuts of the ordered colors using exact rational arithmetic."""
    best = Fraction()
    n = len(board)
    for bits in range(1 << (n-1)):
        end, value = n, Fraction()
        for i in reversed(range(n)):
            if i == 0 or bits & (1 << (i-1)):
                c = limits[end-1] - (limits[i-1] if i else 0)
                value = (sum(board[i:end])+value)/(c+1)
                end = i
        best = max(best, value)
    return best


def legal(move, limits):
    return min(move) >= 0 and any(move) and all(
        u <= v for u, v in zip(accumulate(move), limits))


def delta(limits):
    v = tuple(b-a for a, b in zip((0,)+limits, limits))
    return v[:-1]+(v[-1]+1,)


def add(x, y):
    return tuple(a+b for a, b in zip(x, y))


def subtract(x, y):
    return tuple(a-b for a, b in zip(x, y))


def direct(limits, extent):
    # Components are nonnegative, so lexicographic order puts all children first.
    lengths = {}
    moves = [m for m in product(range(extent), repeat=len(limits)) if legal(m, limits)]
    for x in product(range(extent), repeat=len(limits)):
        opts = [lengths[y] for m in moves if (y := subtract(x, m)) in lengths]
        evens = [a for a in opts if a % 2 == 0]
        lengths[x] = 1 + (min(evens) if evens else max(opts, default=-1))
        # No dependence on which available winning move or forced reply is used.
        require(len(set(evens or opts)) <= 1, (limits, x, opts))
    return lengths


def check_boards():
    cases = systems = tests = 0
    for n in range(1, 5):
        for limits in combinations(range(1, 7), n):
            systems += 1
            shift = delta(limits)
            data = direct(limits, (0, 20, 10, 6, 5)[n])
            for x, length in data.items():
                cases += 1
                low, high = levels(x, limits)
                v = partition_value(x, limits)
                require((low[0], high[0]) == (floor(v), ceil(v)), (limits, x, v))
                require(low[0]+high[0] == length, (limits, x, length))
                y = projection(x, limits)
                require(y in data and data[y] == length-length%2, (limits, x, y))
                require(legal(subtract(x, y), limits) if length%2 else x == y, (limits, x, y))
                require(partition_value(add(x, shift), limits) == v+1, (limits, x))
                if length%2 == 0:
                    tests += 1
                    wins = []
                    for i in range(n):
                        trial = list(x)
                        trial[i] += limits[i]+1
                        p, q = levels(trial, limits)
                        wins.append(p[0] != q[0])
                    expect = tuple(length//2*a for a in shift)
                    require((not any(wins)) == (x == expect), (limits, x, expect))
    print(f"Verified {cases:,} boards in {systems} systems, including {tests:,} shift tests.")


def side_check():
    # Derive all five side-pile outcomes directly, without the packed word
    # or a Grundy calculation. A move acts in precisely one component.
    source = (Path(__file__).parent/"lean"/"Digits.lean").read_text(encoding="utf8")
    words = {int(k): int(w, 16) for k, w in re.findall(r"\| (\d+) => (0x[0-9a-f]+)", source)}
    count = larger = 0
    for k in (*range(4, 13), 17, 29):
        win = {}
        for x in product(range(5), range(7), range(k)):
            r, g, b = x
            children = []
            for a in range(min(r, 2)+1):
                for c in range(min(g, 3-a)+1):
                    for t in range(int(a+c == 0), min(b, k-a-c)+1):
                        children.append((r-a, g-c, b-t))
            for s in range(5):
                win[x, s] = (any(not win[y, s] for y in children)
                             or any(not win[x, u] for u in range(s)))
            losses = [s for s in range(5) if not win[x, s]]
            require(len(losses) <= 1, (k, x, losses))
            base = min(k, 8)
            col = b if k <= 8 else (b+8-k if b >= k-2 else min(5, b))
            digit = (words[base] >> (3*((7*r+g)*base+col))) & 7
            require((losses or [5]) == [digit], (k, x, losses, digit))
            if k <= 8:
                count += 1
            else:
                larger += 1
        require(not win[(2, 5, 1), 4] and win[(4, 6, k-1), 4], k)
    print(f"Reconstructed {count:,} packed labels and checked {larger:,} larger boards.")


def puzzle():
    x, y, limits = (1002, 1025), (998, 1029), (2, 4)
    options = [m for m in product(range(3), range(5)) if legal(m, limits)]
    require(len(options) == 11, options)
    winning = [m for m in options if partition_value(subtract(x, m), limits).denominator == 1]
    require(winning == [(2, 2)] and projection(x, limits) == (1000, 1023), winning)
    require(partition_value(x, limits) == Fraction(4031, 9), x)
    require(partition_value(y, limits) == 447, y)
    require([sum(v[0] for v in levels(z, limits)) for z in (x, y)] == [895, 894], (x, y))
    print("Checked 11 openings, the unique winning move and both lengths for 2,027 counters.")


if __name__ == "__main__":
    puzzle()
    check_boards()
    side_check()
