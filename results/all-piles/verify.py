"""Compare the full and reduced move sets by independent enumeration."""

from itertools import combinations, product
from pathlib import Path
import csv


def value(caps, x):
    q = min(v//(a+1) for v, a in zip(x, caps))
    return min(v-q*(a+1) for v, a in zip(x, caps))


def choose(caps, x, target=0):
    """Return a move to any smaller label."""
    if target < 0 or target >= value(caps, x):
        raise ValueError("The target should be a smaller nonnegative label")
    q = min(v//(a+1) for v, a in zip(x, caps))
    excess = [v-q*(a+1)-target for v, a in zip(x, caps)]
    t = min(u for u, a in zip(excess, caps) if u <= a)
    return tuple(min(a, t) for a in caps)


def direct(moves, width):
    table = {}
    for x in product(*(range(n+1) for n in width)):
        seen = set()
        for move in moves:
            y = tuple(a-b for a, b in zip(x, move))
            if y in table:
                seen.add(table[y])
        g = 0
        while g in seen:
            g += 1
        table[x] = g
    return table


def verify():
    cases = boards = choices = witnesses = 0
    tests = [(a, b) for a in range(1, 6) for b in range(1, 6)]
    tests += list(product(range(1, 4), repeat=3))
    tests += [(10, 9), (2, 4, 3, 1), (1,), (7,)]
    for caps in tests:
        cases += 1
        size = max(caps)
        full = list(product(*(range(1, a+1) for a in caps)))
        few = [tuple(min(a, i) for a in caps) for i in range(1, size+1)]
        width = tuple(3*a+3 for a in caps)
        large = direct(full, width)
        reduced = direct(few, width)
        if large != reduced or max(large.values()) != size:
            raise ValueError(caps)
        for x, g in large.items():
            boards += 1
            if value(caps, x) != g:
                raise ValueError((caps, x, g))
            for target in range(g):
                u = choose(caps, x, target)
                y = tuple(a-b for a, b in zip(x, u))
                if u not in few or reduced.get(y) != target:
                    raise ValueError((caps, x, target, u))
                choices += 1
        for i, a in enumerate(caps):
            for j in range(1, a+1):
                x = tuple(j if n == i else c+1 for n, c in enumerate(caps))
                wins = [u for u in full if large.get(tuple(v-w for v, w in zip(x, u))) == 0]
                if not wins or any(u[i] != j for u in wins):
                    raise ValueError((caps, x, wins))
                witnesses += 1
    print(f"Verified {cases} cap lists, {boards:,} boards, {choices:,} target moves "
          f"and {witnesses:,} necessary amounts.")


def growth(word, bound):
    high = 0
    for n in word:
        if n > high+1:
            return False
        high = max(high, n)
    return high == bound


def check_words():
    tested = 0
    for a, b in ((3, 2), (4, 2), (4, 3), (4, 4), (5, 3)):
        width = (a+1, b+1)
        all_moves = list(product(range(1, a+1), range(1, b+1)))
        full = direct(all_moves, width)
        for word in product(range(1, b+1), repeat=a):
            reduced = direct(list(enumerate(word, start=1)), width)
            agrees = all((reduced[x] == 0) == (g == 0) for x, g in full.items())
            if agrees != growth(word, b) or (agrees and reduced != full):
                raise ValueError((a, b, word))
            tested += 1
    count = set()
    for repeat in combinations(range(10), 2):
        # Label blocks in order of first appearance, repeating one pair.
        word = []
        for i in range(10):
            word.append(word[repeat[0]] if i == repeat[1] else max(word, default=0)+1)
        if not growth(word, 9):
            raise ValueError(word)
        count.add(tuple(word))
        game = direct(list(enumerate(word, start=1)), (22, 20))
        if any(g != value((10, 9), x) for x, g in game.items()):
            raise ValueError(word)
    if len(count) != 45:
        raise ValueError(len(count))
    with (Path(__file__).parent/"45-move-lists.csv").open(encoding="utf8", newline="") as stream:
        rows = list(csv.reader(stream))[1:]
    if len(rows) != len(count):
        raise ValueError("Wrong number of solutions")
    for i, (row, word) in enumerate(zip(rows, sorted(count)), 1):
        repeated = next(v for v in word if word.count(v) == 2)
        if list(map(int, row)) != [i, *word, repeated]:
            raise ValueError((row, word))
    print(f"Compared all {tested} small words and all 45 optimal lists for the 90-move game.")


if __name__ == "__main__":
    verify()
    check_words()
