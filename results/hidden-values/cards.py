"""A coin pile and a deck of visible cards. Each row names its hidden bonuses."""

import argparse
from collections import Counter, defaultdict, deque


def erase(rows, r=1):
    """Erase one set of r bonuses at a time. Assume groups as in PROOF.md."""
    cells = [set(row) for row in rows]
    where = defaultdict(list)
    for i, row in enumerate(cells):
        for x in row:
            where[x].append(i)
    todo = deque(i for i, row in enumerate(cells) if len(row) == r)
    trace = []
    while todo:
        i = todo.popleft()
        if len(cells[i]) != r:
            continue
        group = frozenset(cells[i])
        trace.append(group)
        for x in group:
            for j in where[x]:
                cells[j].remove(x)
                if len(cells[j]) == r:
                    todo.append(j)
    return trace


def classify(rows, r=1):
    """Describe all winners as (coin take, how many free to take, sweeps).

    Any choice of the specified number of free cards works. Zero means no
    such turn. Each sweep consists of every free card and one list of keys.
    The two kinds of card plays are alternatives to taking coins.
    """
    if not groups_ok(rows, r):
        raise ValueError("Use a positive pile and at least r identical copies of each bonus")
    groups = defaultdict(list)
    for i, row in enumerate(rows):
        groups[frozenset(row)].append(i)
    free = groups[frozenset()]
    coins = max(0, r - len(free))
    if len(erase(rows, r)) % 2 == 0:
        return coins, max(0, len(free) - r), []
    return coins, 0, [free + ids for row, ids in groups.items() if len(row) == r]


def groups_ok(rows, r):
    """The hidden cards with each nonempty incidence pattern come in groups of at least r."""
    if r < 1:
        return False
    if r == 1:
        return True
    where = defaultdict(list)
    for i, row in enumerate(rows):
        for x in row:
            where[x].append(i)
    return all(n >= r for n in Counter(map(tuple, where.values())).values())


def grundy(rows, r=1):
    """Return the exact value if certified here, else None. Bonuses are named individually."""
    if not groups_ok(rows, r):
        raise ValueError("Each hidden bonus needs at least r copies including itself")
    free = sum(not row for row in rows)
    if free < r:
        return free
    hidden = len(set().union(*rows))
    count = len(erase(rows, r))
    if count*r < hidden:
        return r if free == r and count % 2 == 0 else None
    f, rem = divmod(free, r)
    t = f*(f+1)//2
    if count <= t:
        return hidden + len(rows)
    return (t + (count-1-t) % (f+1))*r + rem


def balance_example(m=10):
    """One labeled card for every nonempty subset of m letters, and some blanks."""
    labels = [{i for i in range(m) if x >> i & 1} for x in range(1, 1 << m)]
    return [grundy(labels + [set() for _ in range(n)]) for n in (3, 4)]


def deck(m, extra=None):
    """First a blank, then m labeled cards. Extra indices start at zero."""
    rows = [set()] + [{i - 1, i} if i else {0} for i in range(m)]
    if extra is not None:
        t, j = extra
        if not (0 <= t < m and 0 <= j < m and j not in rows[t + 1]):
            raise ValueError("Choose a numbered card and a new letter within range")
        rows[t + 1].add(j)
    return rows


def flips(m):
    k = m // 2
    return k * (k + 1 if m % 2 else k - 1)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--size", type=int, default=9, help="number of labeled cards")
    parser.add_argument("--extra", type=int, nargs=2, metavar=("CARD", "LETTER"),
                        help="zero-based, e.g. 6 7 to turn FG into FGH")
    parser.add_argument("--jump", action="store_true", help="use all 1,023 nonempty labels")
    args = parser.parse_args()
    if args.jump:
        for f, g in zip([3, 4], balance_example()):
            print(f"{f} blanks with 1,023 labels and 10 bonuses balance {g} coins.")
        return
    m = args.size
    if m < 1:
        parser.error("Use a positive deck size")
    try:
        rows = deck(m, args.extra)
    except ValueError as e:
        parser.error(str(e))
    trace = erase(rows)
    label = lambda j: chr(65 + j) if m <= 26 else str(j)
    if m <= 26:
        print("Cards:", " ".join("".join(map(label, sorted(row))) or "blank" for row in rows))
        print("Erased:", " ".join(label(next(iter(group))) for group in trace) or "none")
    print(f"{len(trace)} erased out of {m}.")
    print(f"Legal turns: {1 << (m + 1) if m < 200 else '2^' + str(m + 1)}.")
    value = grundy(rows)
    if value is not None:
        print(f"Balances {value} coins.")
    turns = classify(rows)
    if turns == (0, 0, [[0, 1]]):
        print(f"Only winner: take blank and {label(0)} together.")
    elif turns == (0, 0, []):
        print("Second player wins.")
    else:
        raise AssertionError(turns)
    print(f"From the unedited deck, {flips(m)} of {(m - 1)**2} additions flip the winner.")


if __name__ == "__main__":
    main()
