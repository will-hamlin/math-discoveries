"""Reproduce the column automata from finite games and compare every entry.

The finite search and the merge heuristic are dispensable for verification.
This script only compares results. It never replaces the proof table.
"""

import argparse
from collections import deque
from functools import cache

from columns import Game

# Search horizon, depth of the signatures used to merge candidate states.
PARAMETERS = {
    "Complete": (14, 4), "Diamond": (24, 10), "Fan": (60, 21),
    "Line1": (5, 1), "Line2": (8, 2), "Line3": (11, 4), "Line4": (14, 4),
    "Paw": (24, 10), "Pentagon": (15, 5), "Square": (14, 4),
    "Star": (10, 4), "Triangle": (11, 3),
}

FIRST = -1


def finite_games(game, length):
    """Intern equal suffix trees. A row lists the child IDs and an end bit."""
    leading = game.size
    full = leading - 1
    zero = (0,) * leading
    phase = game.phase
    pool, ids = [], {}

    def intern(t):
        if t not in ids:
            ids[t] = len(pool)
            pool.append(t)
        return ids[t]

    empty = intern(zero + (0,))
    leaf = intern(zero + (1,))

    @cache
    def either(i, j):
        if i == empty or i == j:
            return j
        if j == empty:
            return i
        t, u = pool[i], pool[j]
        children = tuple(either(t[x], u[x]) for x in range(leading))
        return intern(children + (t[-1] | u[-1],))

    @cache
    def build(n, p, possible, previous, required, strict):
        # Postpone the hidden set of the last column by one letter.
        # possible becomes exact on removing the occupied rows to its right.
        # Every vacant cell must be hidden or next to a hidden cell.
        end = (
            p not in (leading, FIRST)
            and not required & ~possible
            and p | game.near[possible] | previous == full
            and not pool[strict[0]][-1]
        )
        if not n:
            return leaf if end else empty
        left = p if p not in (leading, FIRST) else 0
        children = [0] * leading
        for x in reversed(range(leading)):
            new_phase = phase(leading if p == FIRST else p, x)
            hidden = possible & ~x
            if new_phase is None or required & ~hidden:
                continue
            missing = 0 if p == FIRST else full & ~(left | game.near[hidden] | previous)
            cover = game.near[x] | left
            maybe = full & ~cover
            if missing & ~maybe:
                continue

            # strict[k] stores the union of losing continuations after
            # prefixes with extra stones requiring rows k in this column.
            old = 0
            for k, code in enumerate(strict):
                if not k & ~x:
                    old = either(old, code)
            more = [0] * leading
            for y in range(leading):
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

    root = build(length, FIRST, 0, 0, 0, zero)
    build.cache_clear()
    either.cache_clear()
    ids.clear()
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
    signature.cache_clear()
    return tuple(rows)


def reproduce(name):
    game = Game(name)
    length, depth = PARAMETERS[name]
    nodes, initial = finite_games(game, length)
    machine = guess(nodes, initial, depth)
    if machine != game.d:
        raise SystemExit(f"{name}: generated and archived machines differ")
    print(f"{name}: all entries in {len(machine)} rows agree.", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("names", nargs="*", help="specific graph names, or omit to run all")
    args = parser.parse_args()
    for key in args.names or sorted(PARAMETERS, key=lambda k: PARAMETERS[k]):
        reproduce(key)
