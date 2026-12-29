"""An independent all-length proof and literal minimax checks for columns."""

import argparse
from functools import cache
from itertools import combinations, permutations

from columns import Game, NAMES, bits, subsets


GRAPHS = {
    "Line1": (0,),
    "Line2": (2, 1),
    "Line3": (2, 5, 2),
    "Triangle": (6, 5, 3),
    "Line4": (2, 5, 10, 4),
    "Square": (10, 5, 10, 5),
    "Star": (14, 1, 1, 1),
    "Paw": (6, 5, 11, 4),
    "Diamond": (14, 5, 11, 5),
    "Complete": (14, 13, 11, 7),
    "Pentagon": (24, 20, 10, 5, 3),
    "Fan": (30, 21, 11, 5, 3),
}

RULES = {
    "Line1": lambda n: n % 2 == 1,
    "Line2": lambda n: 2 <= n and n % 3 != 1,
    "Line3": lambda n: 0 < n,
    "Triangle": lambda n: 3 <= n and n % 4 != 2,
    "Line4": lambda n: 3 <= n,
    "Square": lambda n: 0 < n and n != 2 and n % 5 != 3,
    "Star": lambda n: 0 < n,
    "Paw": lambda n: 0 < n and n != 2,
    "Diamond": lambda n: 0 < n and n != 2 and n % 7 != 3,
    "Complete": lambda n: 4 <= n and n % 5 != 3,
    "Pentagon": lambda n: 2 <= n and n % 3 != 1,
    "Fan": lambda n: 3 <= n and n % 17 != 4,
}


def census():
    """Classify all labelled simple connected graphs with up to four sites."""
    count = 0
    seen = set()
    for h in range(1, 5):
        pairs = list(combinations(range(h), 2))
        for code in range(1 << len(pairs)):
            edges = [pairs[i] for i in bits(code)]
            adjacent = [0] * h
            for x, y in edges:
                adjacent[x] |= 1 << y
                adjacent[y] |= 1 << x
            used = 1
            for _ in range(h - 1):
                for i in bits(used):
                    used |= adjacent[i]
            if used != (1 << h) - 1:
                continue
            count += 1
            copies = {
                tuple(sum(1 << p.index(j) for j in bits(adjacent[i])) for i in p)
                for p in permutations(range(h))
            }
            matches = [key for key, graph in GRAPHS.items() if graph in copies]
            assert len(matches) == 1
            seen.add(matches[0])
    assert count == 44 and len(seen) == 10


def close(game):
    """Delay one column, unlike Lean which tracks the cells needed on the right.

    Before processing x, q is the state of the actual prefix, alt the set
    of states reached on prefixes already changed by a legal move. For each
    t in the transition, x is contained in t and t uses only old neighbors.
    """
    d = game.d
    n = game.size
    full = n - 1
    final = sum(1 << i for i, row in enumerate(d) if row[-1])
    # The empty-language state contributes nothing to acceptance.
    dead = sum(1 << i for i, row in enumerate(d)
               if not row[-1] and all(q == i for q in row[:-1]))

    @cache
    def extensions(q, x, free):
        return mask(d[q][x | add] for add in subsets(free)) & ~dead

    def mask(values):
        out = 0
        for v in values:
            out |= 1 << v
        return out

    @cache
    def advance(q, alt, x, free):
        out = 0
        for i in bits(alt):
            out |= extensions(i, x, free)
        for add in subsets(free):
            if add:
                out |= 1 << d[q][x | add]
        return d[q][x], out & ~dead

    queue = [(x or n, game.near[x], 0, 0) for x in range(n)]
    seen = set(queue)
    edges = 0
    for p, cover, q, alt in queue:
        x = p & full
        if p != n:
            a, b = advance(q, alt, x, cover & ~x)
            assert bool(d[a][-1]) != bool(b & final), (game.name, p, cover, q, alt)
        for y in range(n):
            if y and p != n and not (x & y):
                continue
            edges += 1
            phase = y if p != n or y else n
            state = (phase, x | game.near[y], *advance(q, alt, x, (cover | y) & ~x))
            if state not in seen:
                seen.add(state)
                queue.append(state)
    extensions.cache_clear()
    advance.cache_clear()
    return len(queue), edges


def check_rule(game):
    # Keep every state achievable by a single stone, and the state on blanks.
    # All rules are periodic from length 5 onward. Periods divide the product
    # of these factors. Use just the relevant one for each shape.
    period = {"Line1": 2, "Line2": 3, "Triangle": 4, "Square": 5, "Diamond": 7,
              "Complete": 5, "Pentagon": 3, "Fan": 17}.get(game.name, 1)
    d = game.d
    q, reached = 0, frozenset()
    seen = set()
    n = 0
    while (q, reached, min(n, 5), n % period) not in seen:
        seen.add((q, reached, min(n, 5), n % period))
        assert any(d[j][-1] for j in reached) == RULES[game.name](n), (game.name, n)
        if n:
            assert bool(game.openings(n)) == RULES[game.name](n)
        reached = frozenset([d[j][0] for j in reached] +
                            [d[q][1 << i] for i in range(game.h)])
        q = d[q][0]
        n += 1
    return n


def literal(game, n):
    """Solve at vertex level without using any machine or interval restriction."""
    g, h = game.graph, game.h
    adj = [0] * (h * n)
    for v in range(h * n):
        x, r = divmod(v, h)
        for w in range(h * n):
            y, s = divmod(w, h)
            if (x == y and g[s] >> r & 1) or (r == s and abs(x - y) == 1):
                adj[v] |= 1 << w
    outcomes = {}
    moves = 0

    def win(board):
        nonlocal moves
        if board in outcomes:
            return outcomes[board]
        avail = 0
        for i in bits(board):
            avail |= adj[i]
        avail &= ~board
        choices = []
        for add in subsets(avail):
            if add:
                moves += 1
                if not win(board | add):
                    choices.append(add)
        outcomes[board] = bool(choices)
        word = [(board >> (h * j)) & ((1 << h) - 1) for j in range(n)]
        assert game.losing(word) == (not choices)
        count, reply = game.reply(word)
        assert len(choices) == count
        if count:
            add = sum(t << (h * j) for j, t in enumerate(reply))
            assert add in choices and add.bit_count() == min(map(int.bit_count, choices))
        else:
            assert reply is None
        return bool(choices)

    for v in range(n * h):
        x, r = divmod(v, h)
        assert game.opening(n, r + 1, x + 1) != win(1 << v)
    return len(outcomes), moves


def main(full):
    if not __debug__:
        raise SystemExit("Run without -O")
    assert set(GRAPHS) == set(NAMES) == set(RULES)
    census()
    states, turns = 0, 0
    for name, graph in GRAPHS.items():
        game = Game(name)
        assert game.graph == graph
        a, b = close(game)
        lengths = check_rule(game)
        print(f"{name}: {len(game.d)} states, {a} delayed cases, {b} edges, "
              f"{lengths} length checks.", flush=True)
        depth = min(8, (16 if full else 12) // game.h)
        for n in range(1, depth + 1):
            s, t = literal(game, n)
            states += s
            turns += t
    chain = [Game(name) for name in ("Line4", "Square", "Diamond", "Complete")]
    assert [len(g.openings(8)) for g in chain] == [4, 0, 12, 0]
    for n in range(1, 106):
        assert ([bool(g.openings(n)) for g in chain] == [True, False, True, False]) == (
            n % 35 in (8, 13, 18, 23, 28, 33)
        )
    print(f"All lengths verified. Direct minimax matched {states:,} positions "
          f"and {turns:,} moves, including reply counts and minimum sizes.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true")
    main(parser.parse_args().full)
