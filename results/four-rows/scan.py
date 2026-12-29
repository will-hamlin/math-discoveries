"""Four-row LinkStones. Read a position, or verify the automaton for all widths.

A hexadecimal digit records each column. Occupied rows from the top down
have values 1, 2, 4, 8. For example, 010000 is the top of column two of
a six-column board. Run this file without arguments to verify the proof.
"""

import argparse
from functools import lru_cache
from pathlib import Path

TABLE = Path(__file__).resolve().parent / "lean" / "machine.txt"
LEADING = 16


def read_table(path=TABLE):
    rows = tuple(tuple(map(int, line.split())) for line in path.read_text().splitlines())
    if not rows or any(
        len(row) != 17
        or any(not 0 <= q < len(rows) for q in row[:16])
        or row[-1] not in (0, 1)
        for row in rows
    ):
        raise ValueError("Each row needs 16 valid destinations and one final bit.")
    return rows


def phase(p, x):
    """16 before the interval, the last nonzero column in it, 0 after it."""
    if not x:
        return LEADING if p == LEADING else 0
    if p == LEADING or p & x:
        return x
    return None


def validate(word):
    p = LEADING
    for x in word:
        if x not in range(16):
            raise ValueError("A column must be between 0 and 15.")
        p = phase(p, x)
        if p is None:
            raise ValueError("Occupied columns must form one interval with adjacent overlap.")
    if p == LEADING:
        raise ValueError("Place the opening stone first.")


def vertical(x):
    return x | x >> 1 | (x << 1 & 15)


def accepts(d, word):
    q = 0
    for x in word:
        q = d[q][x]
    return bool(d[q][-1])


def outcome(d, word):
    """True if the player to move can force a win."""
    validate(word)
    return not accepts(d, word)


def reply(d, word):
    """One winning move with the fewest new stones, or None if no move wins.

    Each layer retains a cheapest path per state and a flag for whether any
    stone was added. Crucially the neighbors are read from the old word.
    The result records only the added stones.
    """
    validate(word)
    best = {(0, False): 0}
    history = []
    for i, x in enumerate(word):
        left = word[i - 1] if i else 0
        right = word[i + 1] if i + 1 < len(word) else 0
        free = (left | vertical(x) | right) & ~x
        new = {}
        via = {}
        for m in range(16):
            if m & ~free:
                continue
            for (q, strict), cost in best.items():
                t = (d[q][x | m], strict or bool(m))
                weight = cost + bin(m).count("1")
                if t not in new or weight < new[t]:
                    new[t] = weight
                    via[t] = ((q, strict), m)
        history.append(via)
        best = new
    final = [t for t in best if t[1] and d[t[0]][-1]]
    if not final:
        return None
    t = min(final, key=best.get)
    move = []
    for layer in reversed(history):
        t, m = layer[t]
        move.append(m)
    return tuple(reversed(move))


def prove_kernel(d):
    """Check P(x) iff no legal successor belongs to P, at every width.

    Unlike the Lean proof, delay a column until its right neighbor arrives.
    For this delayed column p (use x=0 for leading blanks), room already
    includes the old column on the left. q and the set r are automaton states
    BEFORE the delayed column. q is the run on the original board. r covers
    all variants that have already added at least one stone.
    """
    @lru_cache(None)
    def advance(q, r, x, room):
        next_r = set()
        for t in range(16):
            if x & ~t or t & ~room:
                continue
            next_r.update(d[j][t] for j in r)
            if t != x:
                next_r.add(d[q][t])
        return d[q][x], frozenset(next_r)

    todo = [(x or LEADING, vertical(x), 0, frozenset()) for x in range(16)]
    witness = {s: format(x, "x") for x, s in enumerate(todo)}
    edges = 0
    for s in todo:
        p, room, q, r = s
        x = p & 15
        if p != LEADING:
            j, results = advance(q, r, x, room)  # no column on the right
            if bool(d[j][-1]) == any(d[k][-1] for k in results):
                raise ValueError(f"Wrong outcome or missing reply at {witness[s]}")
        for y in range(16):
            g = phase(p, y)
            if g is None:
                continue
            edges += 1
            nxt = (g, x | vertical(y), *advance(q, r, x, room | y))
            if nxt not in witness:
                witness[nxt] = witness[s] + format(y, "x")
                todo.append(nxt)
    return len(todo), edges


def opening(n, c, r):
    """Does the player opening on column c and row r win? Both start at 1."""
    if not (1 <= c <= n and 1 <= r <= 4):
        raise ValueError("Opening outside board.")
    outer = r in (1, 4)
    columns = (
        (2, 4) if outer else (3,),
        (3, 4),
        (4,),
        (2,) if outer else (),
        (1, 2, 3, 4),
    )
    return c % 5 in columns[n % 5]


def prove_openings(d):
    """Check the residue table for all numbers of blank columns on each side."""
    q = 0
    for a in range(5):
        for r in range(4):
            j = d[q][1 << r]
            seen = set()
            b = 0
            while (j, b % 5) not in seen:
                seen.add((j, b % 5))
                if bool(d[j][-1]) != opening(a + 1 + b, a + 1, r + 1):
                    raise ValueError(f"Residue table failure at {(a, r, b)}")
                j = d[j][0]
                b += 1
        q = d[q][0]
    if q != 0:
        raise ValueError("Leading zero cycle does not return to state 0.")


def direct_check(d):
    """Independent minimax using only numbered cells and the old occupied set."""
    tested = 0
    for n in range(1, 5):
        neighbors = [
            sum(1 << j for j in range(4 * n)
                if abs(i // 4 - j // 4) + abs(i % 4 - j % 4) == 1)
            for i in range(4 * n)
        ]

        @lru_cache(None)
        def cost(s):
            free = 0
            for i, adjacent in enumerate(neighbors):
                if s >> i & 1:
                    free |= adjacent
            free &= ~s
            m = free
            result = None
            while m:
                if cost(s | m) is None:
                    stones = bin(m).count("1")
                    result = stones if result is None else min(result, stones)
                m = (m - 1) & free
            word = tuple(s >> (4 * i) & 15 for i in range(n))
            if outcome(d, word) != (result is not None):
                raise ValueError(f"Direct outcome mismatch at {word}")
            move = reply(d, word)
            if move is None:
                if result is not None:
                    raise ValueError(f"Missing winning move at {word}")
            else:
                m = sum(t << (4 * i) for i, t in enumerate(move))
                if not m or m & ~free or bin(m).count("1") != result or cost(s | m) is not None:
                    raise ValueError(f"Illegal, losing or nonminimal reply at {word}")
            return result

        for i in range(4 * n):
            cost(1 << i)
        tested += cost.cache_info().currsize
    return tested


def verify_machine():
    d = read_table()
    states, edges = prove_kernel(d)
    prove_openings(d)
    total = direct_check(d)
    damaged = list(d)
    i = d[0][1]
    damaged[i] = d[i][:-1] + (1 - d[i][-1],)
    try:
        prove_kernel(damaged)
    except ValueError as err:
        if "at 1" not in str(err):
            raise
    else:
        raise ValueError("The bad one-column outcome was accepted.")
    print(f"Verified {len(d)} automaton states using {states} cases and {edges} transitions.")
    print(f"Every opening classified. Direct minimax matched all {total} reachable positions through width 4.")


def digits(word):
    return "".join(format(x, "x") for x in word)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("board", nargs="?", help="occupied columns, one hex digit each")
    args = parser.parse_args()
    if args.board is None:
        verify_machine()
    else:
        try:
            original = tuple(int(x, 16) for x in args.board)
            move = reply(read_table(), original)
        except ValueError as error:
            parser.error(str(error))
        if move is None:
            print("The player to move loses against perfect play.")
        else:
            print("The player to move wins. Add", digits(move))
            print("Resulting board", digits(x | m for x, m in zip(original, move)))
