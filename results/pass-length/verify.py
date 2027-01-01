"""Independent finite checks for the two-counter period.

Use the actual pile sizes and all subsets of labels of size one or two.
The separate graph test enumerates both kinds of edge explicitly.
"""
from functools import cache
from itertools import combinations
from pathlib import Path
import re


def require(b, detail):
    if not b:
        raise AssertionError(detail)


def choose(children):
    if not children:
        return 0
    losses = [t for t in children if t % 2 == 0]
    return 1 + (min(losses) if losses else max(children))


def canonical(x):
    return tuple(sorted(t for t in x if t))


@cache
def length(x):
    nxt = set()
    for k in (1, 2):
        for selected in combinations(range(len(x)), k):
            y = list(x)
            for i in selected:
                y[i] -= 1
            nxt.add(canonical(y))
    return choose([length(y) for y in nxt])


def partitions(m, least=1):
    if not m:
        yield ()
    for a in range(least, m+1):
        for y in partitions(m-a, a):
            yield (a,) + y


def table():
    # Check every entry actually supplied to Lean, including permutations.
    source = Path(__file__).with_name("lean").joinpath("Table.lean").read_text(encoding="utf-8")
    rows = re.findall(r"\| \[([0-9,]*)\] =>\s*([\[\]0-9,\n ]+)(?=\n  \|)", source)
    count = 0
    for encoded, raw in rows:
        x = tuple(int(j)+1 for j in encoded.split(",") if j)
        vals = [int(v) for v in re.findall(r"[0-9]+", raw)]
        require(len(vals) == 84, (x, len(vals)))
        for p in range(7):
            for q in range(12):
                t = length(canonical(x+(p,q)))
                require(t == vals[12*p+q], (x,p,q,t))
                count += 1
    require(count == 1428, count)
    print(f"All {count:,} entries of the Lean table agree with direct play.")


def piles():
    count = 0
    for total in range(1, 32):
        for x in partitions(total):
            p = x[-1]
            if sum(x[:-1]) <= p+3:
                z = x[:-1] + (p+2,)
                require(length(z) == length(x)+2, (x,z,length(x),length(z)))
                count += 1
    for n in range(1, 36, 2):
        t = length((1,)*5 + (n,))
        require(t == (4 if n == 1 else n+2), (n,t))
    print(f"All {count:,} eligible partitions through 31 counters passed.")
    print("Six ones last four turns. The lengths at 3, 5 and 7 are 5, 7 and 9.")


@cache
def stairs(h, n, roof=False):
    children = []
    if n:
        children.append(stairs(h, n-1, roof))
    if roof:
        children.append(stairs(h, n))
    else:
        if h >= 2:
            children.append(stairs(h-1, n))
            if n:
                children.append(stairs(h-1, n-1))
        if h % 2:
            children.append(stairs(0, n))
    return choose(children)


def graphs():
    # Four numbered vertices. An edge j -> i (i < j) is absent,
    # available by itself, or available with and without a counter.
    pairs = list(combinations(range(4), 2))
    for code in range(3**len(pairs)):
        moves = [[] for _ in range(4)]
        number = code
        for i, j in pairs:
            number, typ = divmod(number, 3)
            if typ:
                moves[j].append((i, typ == 2))
        heights = []
        lengths = []
        for j in range(4):
            h = max([heights[i]+1 for i, _ in moves[j]], default=0)
            heights.append(h)
            row = []
            for n in range(16):
                children = [lengths[i][n] for i, _ in moves[j]]
                if n:
                    children.append(row[-1])
                    children.extend(lengths[i][n-1] for i, both in moves[j] if both)
                row.append(choose(children))
                if n >= h+2:
                    require(row[n] == row[n-2]+2, (code,j,n,row))
                if n >= max(h+1, 2):
                    require((row[n]-row[n-2]) % 2 == 0, (code,j,n,row))
            lengths.append(row)
    print("All 729 edge assignments on four ordered vertices passed.")
    for h in range(2, 81):
        for n in range(86):
            if h % 2 == 0:
                a = 2 if n<h else (h-1 if n%2 == 0 else h)
                require(stairs(h,n,True) == n+(3 if n<=h else h+1), (h,n,"roof"))
            else:
                a = 1 if n%2 == 0 else (2 if n<h else h)
            require(stairs(h,n) == n+a, (h,n))
        require((stairs(h,h)-stairs(h,h-2)) % 2 == 1, h)
        if h >= 4:
            root, roof = (h-1, True) if h%2 else (h, False)
            require(stairs(root,h+1,roof) != stairs(root,h-1,roof)+2, h)
    print("Both sharpness families passed through height 80.")


if __name__ == "__main__":
    table()
    piles()
    graphs()
