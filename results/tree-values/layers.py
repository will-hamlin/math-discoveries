"""Exact LinkStones values on any tree with all vertices within two edges of its center."""
import argparse
from functools import cache
from itertools import groupby, product
from collections import Counter


def low(mask):
    return ((mask+1) & ~mask).bit_length()-1


def options(arms):
    """Leave any proper submultiset of the previously unplayed branches."""
    part = [tuple(g) for _, g in groupby(arms)]
    for counts in product(*(range(len(block)+1) for block in part)):
        if sum(counts) < len(arms):
            yield tuple(v for block, count in zip(part, counts) for v in block[:count])


@cache
def row(arms, free):
    """Return the value and mask of all options plus that value."""
    # Free-only moves give all earlier entries. Each option with
    # both kinds of moves is present at an earlier free count.
    locked = sum(arms)
    if free >= locked:
        h = len(arms)+locked+free
        return h, (1 << (h+1))-1
    seen = row(arms, free-1)[1] if free else 0
    for rest in options(arms):
        value, _ = row(rest, free+locked-sum(rest))
        seen |= 1 << value
    value = low(seen)
    return value, seen | (1 << value)


def after_branch(others, direct, size):
    """One branch head is occupied, and its tips plus the hub are available."""
    if size < direct:
        return size
    seen = 0
    for t in range(size+1):
        seen |= 1 << row(others, direct+t)[0]
        value = low(seen)
        seen |= 1 << value
    return value


def openings(direct, sizes):
    """Yield opening category, value and number of equivalent vertices."""
    if direct < 0 or any(s < 1 for s in sizes):
        raise ValueError("Use a nonnegative direct count and positive branch sizes")
    arms = tuple(sorted(sizes))
    yield "hub", row(arms, direct)[0], 1
    if direct:
        yield "direct", int(row(arms, direct-1)[0] == 0), direct
    for s, count in Counter(arms).items():
        j = arms.index(s)
        rest = arms[:j] + arms[j+1:]
        yield f"branch {s}", after_branch(rest, direct, s), count
        yield f"tip {s}", int(after_branch(rest, direct, s-1) == 0), s*count


def value(direct, sizes):
    return low(sum(1 << x for x in {z for _, z, _ in openings(direct, sizes)}))


def shapes(n, least=2):
    """Partitions of n-1 as direct leaves (1) and unordered branches (size+1)."""
    yield n-1, ()
    for size in range(least, n):
        for d, rest in shapes(n-size, size):
            yield d, (size-1,)+rest


def census(limit):
    first = {}
    for n in range(1, limit+1):
        count = Counter()
        for d, m in shapes(n):
            x = value(d, m)
            count[x] += 1
            if x not in first:
                first[x] = n, d, m
        yield n, count, first


def small_family(k, direct=None, dent=False):
    """Branch sizes of the construction. The dented version moves one leaf."""
    if k < 1 or (dent and k < 3):
        raise ValueError("Use k >= 1, or k >= 3 for the pair")
    d = k+1 if direct is None else direct
    if d <= k:
        raise ValueError("Use a direct count above k")
    return d+int(dent), tuple(1 if dent and j == 2 else j for j in range(1, k))


def pair(k, direct=None):
    """No state enumeration needed for these two boards."""
    if k < 3:
        raise ValueError("The pair starts at k=3")
    l = k+1 if direct is None else direct
    if l <= k:
        raise ValueError("Keep more than k direct leaves on the right")
    order = 1 + l + (k-1)*(k+2)//2
    return order, 2, k


def main():
    p = argparse.ArgumentParser(description=__doc__)
    cmds = p.add_subparsers(dest="action", required=True)
    game = cmds.add_parser("game", help="hub with direct leaves and branch sizes")
    game.add_argument("direct", type=int)
    game.add_argument("arms", nargs="*", type=int)
    riddle = cmds.add_parser("pair", help="two trees differing by one leaf")
    riddle.add_argument("k", type=int)
    riddle.add_argument("direct", type=int, nargs="?", help="right hub's leaf count")
    limit = cmds.add_parser("census", help="exhaust all centered profiles through N dots")
    limit.add_argument("N", type=int)
    args = p.parse_args()
    try:
        if args.action == "pair":
            n, x, y = pair(args.k, args.direct)
            print(f"{n:,} dots on each board, {2*n:,} legal openings.")
            print(f"Left value {x:,}. Right value {y:,}.")
            print("Only the branch with two tips on the right wins.")
        elif args.action == "game":
            for name, v, count in openings(args.direct, args.arms):
                print(f"{name:14} {v:4}  ({count} choices)")
            print(f"Empty board value {value(args.direct, args.arms)}.")
        else:
            print("dots   profiles   max   count at max")
            for n, c, first in census(args.N):
                print(f"{n:4}   {sum(c.values()):8}   {max(c):3}   {c[max(c)]:6}", flush=True)
    except ValueError as e:
        p.error(str(e))


if __name__ == "__main__":
    main()
