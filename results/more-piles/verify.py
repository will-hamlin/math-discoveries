"""Independent slow Moore Nim recursion and exact checks of the published data.

Standard library only. The input pile sizes are ordinary nonnegative integers.
"""
import ast
import re
from functools import cache
from itertools import groupby, product
from pathlib import Path


def require(test, context):
    if not test:
        raise AssertionError(context)


def partitions(total, low=1):
    if not total:
        yield ()
        return
    for i in range(low, total+1):
        for w in partitions(total-i, i):
            yield (i,) + w


def canonical(x):
    return tuple(sorted(i for i in x if i))


def moves(k, x):
    groups = [(size, len(list(run))) for size, run in groupby(x)]
    for chosen in product(*(range(min(count, k)+1) for _, count in groups)):
        if 1 <= sum(chosen) <= k:
            y = []
            for (size, count), use in zip(groups, chosen):
                if size > 1:
                    y.extend([size-1]*use)
                y.extend([size]*(count-use))
            yield tuple(y)


@cache
def length(k, x):
    if not x:
        return 0
    # A winning player must leave an even length and chooses the shortest.
    # A losing player faces odd lengths only and chooses the longest.
    children = [length(k, y) for y in moves(k, x)]
    even = [r for r in children if r % 2 == 0]
    return 1 + (min(even) if even else max(children))


def formula(k, x):
    """The explicit formula. Return None outside the proved range."""
    if k < 2 or any(i < 0 for i in x):
        raise ValueError("Use k >= 2 and nonnegative sizes")
    s = sum(x)
    o = sum(i % 2 for i in x)
    e = sum(i > 0 for i in x)-o
    u, v = o-x.count(1), e-x.count(2)
    f = o + 2*e
    w, h = f+u, f+2*u+v
    if h > 3*k+2 or not (w <= 2*k+2 or 2*(u+v) <= k+1
                         or sum(min(i, 4) for i in x) <= 3*k+3):
        return None

    def even_score(total, number):
        if number <= k:
            return total
        return total+2-2*k if number == k+1 else total-2

    def third_score(total, evens):
        return total+2*max(1, evens)-2*k

    if not o:
        return even_score(s, e)
    if o == k+1 and not e:
        return s+1-k
    if o > k and f == 2*k+2 and not u:
        return third_score(s, e)
    children = []
    if o <= k:
        children.append(even_score(s-o, e+u))
    if o+e >= k+1 and e+u <= k+1 and k+1 < f <= 2*k+1:
        children.append(s+2-f)
    j = w-2*k-2
    if j >= 0 and 1 <= j+u <= k and j+u+v <= o+e:
        left = e+u-min(j, e-v)
        if 2*left <= k+1:
            children.append(third_score(s-j-u, left))
    return 1+min(children)


def cells():
    source = (Path(__file__).parent / "lean" / "Cells.lean").read_text(encoding="utf-8")
    seen = set()
    for k, key, word, tail in re.findall(
            r"\| (3|4),(\d+) => (0x[0-9a-f]+) -- (\[.*?\])", source):
        k, w, packed = int(k), tuple(ast.literal_eval(tail)), int(word, 16)
        code = 1
        for i in reversed(w):
            code = 1+(code << i)
        require(int(key) == code and (k, w) not in seen, (k, w, code))
        for p, q in product(range(6), repeat=2):
            actual = length(k, canonical(w+(p, q)))
            require(packed & 31 == actual, (k, w, p, q, packed & 31, actual))
            packed >>= 5
        require(not packed, (k, w))
        seen.add((k, w))
    expected = {(k, w) for k in (3, 4) for i in range(2*k+1) for w in partitions(i)}
    expected.update((k, (1,)*(2*k+1)) for k in (3, 4))
    require(seen == expected, seen ^ expected)
    return 36*len(seen)


def main():
    print(f"Recomputed {cells():,} certificate entries.")
    counts = [0]*5
    for k in range(2, 9):
        for total in range(min(26, 3*k+6)+1):
            for x in partitions(total):
                d = length(k, x)
                a = formula(k, x)
                if total <= 3*k+2:
                    require(a is not None, (k, x))
                if a is not None:
                    require(a == d, ("formula", k, x, d, a))
                    counts[0] += 1
                n = x[-1] if x else 0
                mass = total-n
                if mass <= n+2*k:
                    after = length(k, x[:-1]+(n+2,))
                    flip = n == 1 and mass == 2*k+1
                    require((after % 2 != d % 2) == flip, ("winner", k, x))
                    counts[1] += 1
                    if mass < n+2*k:
                        require(after == d+2, ("length", k, x, d, after))
                        counts[2] += 1
                for q in set(x):
                    if q < 3:
                        continue
                    rest = list(x)
                    rest.remove(q)
                    if sum(rest) < 3*k or (k >= 3 and sum(rest[:-1]) <= 2*k):
                        require(length(k, canonical(rest+[q+2])) == d+2, ("free", k, x, q))
                        counts[3] += 1
        for m, d in ((k, 2*k), (k+1, 4), (k+2, 2*k+2)):
            require(length(k, (2,)*m) == d, ("extra pile", k, m))
        require(length(k, (1,)*(3*k+3)) == 6, ("cutoff", k))
        for t in range(4):
            large = 3+2*t
            x = (1,)*(2*k+1)+(large,)
            require(length(k, x) == large+2, ("puzzle", k, t))
            for b in (0, 1):
                for j in range(1-b, k+1-b):
                    y = (1,)*(2*k+1-j)+(large-b,)
                    require((length(k, y) % 2 == 0) == (j == b == 1), ("move", k, t, b, j))
                    counts[4] += 1
        length.cache_clear()
    require([formula(1000, (2,)*j) for j in (1000, 1001, 1002)] == [2000, 4, 2002],
            "poster")
    require(formula(1000, (1,)*2001+(2000001,)) == 2000003, "two million")
    print("Checked {:,} formulas, {:,} winners, {:,} length shifts, {:,} shifts "
          "without a largest-pile condition and {:,} opening types.".format(*counts))


if __name__ == "__main__":
    main()
