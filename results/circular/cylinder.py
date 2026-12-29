"""LinkStones on a three-row cylinder. Standard Python 3.10 or newer.

    python -B cylinder.py 24
    python -B cylinder.py 27 --reply top
    python -B cylinder.py --board 1 0 0 0 0 4 7

Rows top, middle and bottom have weights 1, 2, 4 in each column.
A returned move gives exactly the new stones in the original order.
"""

import argparse
from pathlib import Path


def table():
    raw = Path(__file__).with_name("table.txt").read_text(encoding="ascii")
    rows = [tuple(map(int, line.split())) for line in raw.splitlines()]
    if len(rows) < 2 or any(len(r) != 9 or r[-1] not in (0, 1) or
                           any(q < 0 or q >= len(rows) for q in r[:-1]) for r in rows):
        raise ValueError("Invalid machine")
    if rows[1] != (1,) * 8 + (0,):
        raise ValueError("State 1 must be a rejecting sink")
    return tuple(rows)


def opening(n, row):
    """Can Player 1 force a win by taking this row in any column?"""
    if n < 1 or row not in range(3):
        raise ValueError("Expected positive width and row index 0, 1 or 2")
    if n >= 20:
        return n % 3 == (2 if row == 1 else 1)
    if row == 1:
        return n in (2, 5, 9, 11, 14, 16)
    return n in (1, 3, 6, 9, 11, 12, 16)


def span(x):
    """Occupied plus vertically available seats in a column."""
    return (x | (x >> 1) | (x << 1)) & 7


def cut(board):
    """Choose an occupied first column and require a reachable position.

    Exactly the nonempty connected occupied sets can arise. A spanning
    tree lets us add each new stone beside an earlier one.
    """
    board = tuple(board)
    if any(not isinstance(x, int) or x not in range(8) for x in board):
        raise ValueError("Column masks must be integers from 0 through 7")
    if not any(board):
        raise ValueError("Make the first move before asking for a reply")
    n = len(board)
    pos = next(i for i, x in enumerate(board) if x)
    seen = [0] * n
    active = [(pos, board[pos] & -board[pos])]
    while active:
        i, z = active.pop()
        fresh = z & board[i] & ~seen[i]
        if not fresh:
            continue
        seen[i] |= fresh
        active.extend(((i, span(fresh)), ((i-1) % n, fresh), ((i+1) % n, fresh)))
    if tuple(seen) != board:
        raise ValueError("The occupied cells must be connected")
    return board[pos:] + board[:pos], pos


def subsets(mask):
    full = mask
    while True:
        yield mask
        if not mask:
            break
        mask = (mask - 1) & full


class Cylinder:
    def __init__(self):
        self.rows = table()

    def marked(self, columns):
        """Read directly. Caller has put a nonzero column first."""
        q = 0
        for x in columns:
            q = self.rows[q][x]
        return bool(self.rows[q][-1])

    def losing(self, board):
        """Whether the player to move loses with perfect play."""
        columns, _ = cut(board)
        return self.marked(columns)

    def options(self, board):
        """Count all wins and return a smallest one, or (0, None).

        Every alternative is read by the same deterministic machine.
        Distinct moves leading to a common state have identical choices
        for their remaining columns, all tested against the old board.
        """
        old, pos = cut(board)
        if self.marked(old):
            return 0, None
        # Passing can be ignored since the original board is unmarked.
        # For each machine state keep the number of paths, lowest cost,
        # and a chain of the choices on one minimum-cost path.
        live = {0: (1, 0, None)}
        n = len(old)
        for i, x in enumerate(old):
            available = (span(x) | old[i-1] | old[(i+1) % n]) & ~x
            fresh = {}
            for z in subsets(available):
                for q, (ways, cost, path) in live.items():
                    j = self.rows[q][x | z]
                    if j == 1:
                        continue
                    new_cost = cost + z.bit_count()
                    count, best, trace = fresh.get(j, (0, 3*n + 1, None))
                    if new_cost < best:
                        best, trace = new_cost, (z, path)
                    fresh[j] = (count + ways, best, trace)
            live = fresh
        total, minimum, choice = 0, 3*n + 1, None
        for q, (count, cost, path) in live.items():
            if self.rows[q][-1]:
                total += count
                if cost < minimum:
                    minimum, choice = cost, path
        if not total or not minimum:
            raise ArithmeticError("Non-losing position with no winning turn")
        move = [0] * n
        for i in range(n-1, -1, -1):
            move[(i+pos) % n], choice = choice
        return total, tuple(move)


NAMES = ("top", "middle", "bottom")


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("width", type=int, nargs="?")
    cli.add_argument("--reply", choices=NAMES, help="reply to the named row in column 1")
    cli.add_argument("--board", nargs="+", type=int, help="one occupied mask per column")
    args = cli.parse_args()
    if args.board is not None:
        if args.width is not None or args.reply:
            cli.error("Use --board by itself")
        board = args.board
    else:
        n = args.width
        if not n or n < 1:
            cli.error("Supply the width or --board")
        wins = [name for i, name in enumerate(NAMES) if opening(n, i)]
        print("Winning rows:", ", ".join(wins) if wins else "none")
        print("Winning opening squares:", n * len(wins))
        if not args.reply:
            return
        board = [1 << NAMES.index(args.reply)] + [0] * (n-1)
    try:
        total, best = Cylinder().options(board)
    except ValueError as e:
        cli.error(str(e))
    print("Winning turns:", total)
    if best:
        print("One smallest turn:", *best)


if __name__ == "__main__":
    main()
