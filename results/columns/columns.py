"""Play LinkStones on identical columns joined at corresponding vertices.

Run 'python -B columns.py Diamond 8' for all winning starts at width 8.
Add '--board 10000000' for a reply after a stone on row 1, column 1.
Each digit is one occupied bit mask, in base 32 with digits 0-9 and a-v.
"""

import argparse
from pathlib import Path

TABLES = Path(__file__).resolve().parent / "tables"
DIGITS = "0123456789abcdefghijklmnopqrstuv"
NAMES = tuple(sorted(p.stem for p in TABLES.glob("*.txt")))


def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b


def subsets(x):
    original = x
    while x:
        yield x
        x = (x - 1) & original
    yield 0


def parse_table(path):
    rows = [tuple(map(int, line.split())) for line in path.read_text().splitlines()]
    graph, d = rows[0], rows[1:]
    h = len(graph)
    size = 1 << h
    if not (1 <= h <= 5 and d):
        raise ValueError("Expected one to five sites and a nonempty table")
    for i, neighbors in enumerate(graph):
        if not 0 <= neighbors < size or neighbors >> i & 1:
            raise ValueError("Invalid neighbor mask")
        for j in range(h):
            if neighbors >> j & 1 != graph[j] >> i & 1:
                raise ValueError("Asymmetric adjacency")
    for row in d:
        if (
            len(row) != size + 1
            or row[-1] not in (0, 1)
            or any(not 0 <= t < len(d) for t in row[:-1])
        ):
            raise ValueError("Malformed automaton row")
    return graph, tuple(d)


class Game:
    def __init__(self, name):
        if name not in NAMES:
            raise ValueError(f"Unknown graph {name!r}")
        self.name = name
        self.graph, self.d = parse_table(TABLES / (name + ".txt"))
        self.h = len(self.graph)
        self.size = 1 << self.h
        self.near = []
        for x in range(self.size):
            cover = x
            for j in bits(x):
                cover |= self.graph[j]
            self.near.append(cover)

    def phase(self, p, x):
        """size before the first occupied column, 0 after the last."""
        if not x:
            return self.size if p == self.size else 0
        if p == self.size or p & x:
            return x
        return None

    def validate(self, word):
        p = self.size
        for x in word:
            if x not in range(self.size):
                raise ValueError("Column mask is outside the board")
            p = self.phase(p, x)
            if p is None:
                raise ValueError("Occupied columns must be consecutive and overlap")
        if p == self.size:
            raise ValueError("Place the opening stone first")

    def losing(self, word):
        """Is the player about to move losing?"""
        self.validate(word)
        q = 0
        for x in word:
            q = self.d[q][x]
        return bool(self.d[q][-1])

    def drift(self, q, count):
        """Skip any number of blank columns, using the first repeated state."""
        seen, path = {}, []
        while count:
            if q in seen:
                start = seen[q]
                return path[start + count % (len(path) - start)]
            seen[q] = len(path)
            path.append(q)
            q = self.d[q][0]
            count -= 1
        return q

    def opening(self, n, r, c):
        """Can the first player win from row r, column c? Both start at 1."""
        if not 1 <= r <= self.h or not 1 <= c <= n:
            raise ValueError("Start outside board")
        q = self.d[self.drift(0, c - 1)][1 << (r - 1)]
        return bool(self.d[self.drift(q, n - c)][-1])

    def openings(self, n):
        if n < 1:
            raise ValueError("Width must be positive")
        return [
            (r, c) for r in range(1, self.h + 1) for c in range(1, n + 1)
            if self.opening(n, r, c)
        ]

    def reply(self, word):
        """Count every winning move. Return a shortest one, or (0, None).

        Each winning move is a set. The output word records just the added
        stones. Keep the number of prefixes for each state and whether
        anything changed. A separate cheapest path suffices for a witness.
        """
        self.validate(word)
        best = {(0, False): 0}
        ways = {(0, False): 1}
        history = []
        for i, x in enumerate(word):
            left = word[i - 1] if i else 0
            right = word[i + 1] if i + 1 < len(word) else 0
            free = (left | self.near[x] | right) & ~x
            new, total, via = {}, {}, {}
            for added in subsets(free):
                for (q, strict), cost in best.items():
                    t = self.d[q][x | added], strict or bool(added)
                    weight = cost + added.bit_count()
                    total[t] = total.get(t, 0) + ways[q, strict]
                    if t not in new or weight < new[t]:
                        new[t] = weight
                        via[t] = ((q, strict), added)
            history.append(via)
            best, ways = new, total
        final = [t for t in best if t[1] and self.d[t[0]][-1]]
        if not final:
            return 0, None
        count = sum(ways[t] for t in final)
        t = min(final, key=best.get)
        move = []
        for layer in reversed(history):
            t, added = layer[t]
            move.append(added)
        return count, tuple(reversed(move))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("shape", choices=NAMES)
    parser.add_argument("width", type=int)
    parser.add_argument("--board", help="one base-32 digit per column")
    parser.add_argument("--start", nargs=2, type=int, metavar=("ROW", "COLUMN"))
    args = parser.parse_args()
    game = Game(args.shape)
    if args.width < 1 or (args.start and args.board is not None):
        parser.error("Use a positive width and at most one query")
    if args.board is not None:
        if len(args.board) != args.width or any(c not in DIGITS for c in args.board.lower()):
            parser.error("Supply one base-32 digit per column")
        word = tuple(DIGITS.index(c) for c in args.board.lower())
        count, reply = game.reply(word)
        print("Winning replies:", count)
        if reply:
            print("A shortest winning move:", "".join(DIGITS[c] for c in reply))
    elif args.start:
        print("Winning start" if game.opening(args.width, *args.start) else "Losing start")
    else:
        starts = game.openings(args.width)
        print(f"{len(starts)} winning starts (row, column)")
        for start in starts:
            print(start)


if __name__ == "__main__":
    main()
