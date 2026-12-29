"""Reproduce the 103-state automaton from finite games, then certify it.

The finite search and the merge heuristic are dispensable for verification.
This script only compares results. It never replaces the proof table.
"""

from collections import deque
from functools import cache

from scan import LEADING, phase, prove_kernel, prove_openings, read_table, vertical

FIRST = -1
ZERO = (0,) * 16


def finite_games(length):
    """Intern equal suffix trees. A row has 16 child IDs and an end bit."""
    pool, ids = [], {}

    def intern(t):
        if t not in ids:
            ids[t] = len(pool)
            pool.append(t)
        return ids[t]

    empty = intern(ZERO + (0,))
    leaf = intern(ZERO + (1,))

    @cache
    def either(i, j):
        if i == empty or i == j:
            return j
        if j == empty:
            return i
        t, u = pool[i], pool[j]
        children = tuple(either(t[x], u[x]) for x in range(16))
        return intern(children + (t[-1] | u[-1],))

    @cache
    def build(n, p, possible, previous, required, strict):
        # Postpone the hidden set of the last column by one letter.
        # possible becomes exact on removing the occupied rows to its right.
        # Every vacant cell must be hidden or next to a hidden cell.
        end = (
            p not in (LEADING, FIRST)
            and not required & ~possible
            and p | vertical(possible) | previous == 15
            and not pool[strict[0]][-1]
        )
        if not n:
            return leaf if end else empty
        left = p if p not in (LEADING, FIRST) else 0
        children = [0] * 16
        for x in reversed(range(16)):
            new_phase = phase(LEADING if p == FIRST else p, x)
            hidden = possible & ~x
            if new_phase is None or required & ~hidden:
                continue
            missing = 0 if p == FIRST else 15 & ~(left | vertical(hidden) | previous)
            cover = vertical(x) | left
            maybe = 15 & ~cover
            if missing & ~maybe:
                continue

            # strict[k] stores the union of losing continuations after
            # prefixes with extra stones requiring rows k in this column.
            old = 0
            for k, code in enumerate(strict):
                if not k & ~x:
                    old = either(old, code)
            more = [0] * 16
            for y in range(16):
                if x & ~y:
                    continue
                u = pool[old][y]
                if x != y:
                    # If this is the first change, y > x, so this child
                    # was already computed in descending numeric order.
                    u = either(u, children[y])
                k = y & ~cover
                more[k] = either(more[k], u)
            children[x] = build(n - 1, new_phase, maybe, hidden, missing, tuple(more))
        return intern(tuple(children) + (int(end),))

    root = build(length, FIRST, 0, 0, 0, ZERO)
    return pool, root


def guess(pool, root, depth):
    """Merge prefixes that agree on all suffixes through the chosen depth."""
    labels = [{} for _ in range(depth + 1)]

    @cache
    def signature(i, k):
        t = pool[i]
        if k == 0:
            return t[-1]
        sig = tuple(signature(j, k - 1) for j in t[:-1]) + (t[-1],)
        return labels[k].setdefault(sig, len(labels[k]))

    states, queue = {}, deque()

    def number(i):
        key = signature(i, depth)
        if key not in states:
            states[key] = len(states)
            queue.append(i)
        return states[key]

    number(root)
    rows = []
    while queue:
        t = pool[queue.popleft()]
        rows.append(tuple(number(i) for i in t[:-1]) + (t[-1],))
    return tuple(rows)


if __name__ == "__main__":
    nodes, initial = finite_games(14)
    machine = guess(nodes, initial, 4)
    print("Finite search produced", len(machine), "states.")
    print("Unbounded verification", prove_kernel(machine))
    prove_openings(machine)
    if machine != read_table():
        raise SystemExit("The generated machine differs from the archived table.")
    print("Every entry agrees with the proof table.")
