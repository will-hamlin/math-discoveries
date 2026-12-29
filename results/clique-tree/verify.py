"""Compare the rule to literal minimax on small Cartesian products."""

from argparse import ArgumentParser

from check_pairs import examine
from shapes import shapes
from rooms import corridor, counts, opening_scores, options, tree


def bits(mask):
    while mask:
        x = mask & -mask
        yield x.bit_length() - 1
        mask -= x


def direct(adj, m):
    n = len(adj)
    size = n * m
    hood = [0] * size
    for x in range(size):
        v, i = divmod(x, m)
        for y in range(size):
            w, j = divmod(y, m)
            if (v == w and i != j) or (w in adj[v] and i == j):
                hood[x] |= 1 << y
    mask = (1 << m) - 1

    def unpack(state):
        return [(state >> (v * m)) & mask for v in range(n)]

    # Start at all singletons. Visit every legal successor and count
    # precisely how many are losing. The solver never sees room scores.
    win = {}
    turns = 0

    def solve(state):
        nonlocal turns
        if state in win:
            return win[state]
        available = 0
        for x in bits(state):
            available |= hood[x]
        available &= ~state
        add = available
        good = []
        while add:
            turns += 1
            if not solve(state | add):
                good.append(state | add)
            add = (add - 1) & available
        win[state] = bool(good)
        occ = unpack(state)
        reply, number = options(adj, m, occ)
        assert len(good) == number, (adj, m, occ, len(good), number)
        if good:
            chosen = sum(x << (v * m) for v, x in enumerate(reply))
            assert chosen in good
            target = counts(adj, m, occ)
            for t in good:
                assert [x.bit_count() for x in unpack(t)] == target
        else:
            assert reply is None
        return win[state]

    scores = opening_scores(adj, m)
    for x in range(size):
        assert (not solve(1 << x)) == (scores[x // m] == 1)
    return len(win), turns


def main(full):
    if not __debug__:
        raise SystemExit("Use Python without -O")
    examine(11)
    # The two plans shown on the puzzle card. Both have eight rooms.
    for x in (3, 4):
        adj = tree([(v, v + 1) for v in range(5)] + [(2, 6), (x, 7)], 8)
        assert [i for i, a in enumerate(opening_scores(adj, 2)) if a == 1] == (
            [] if x == 3 else [4]
        )
    boards = states = moves = 0
    limits = [0, 9, 6, 4, 3, 2, 2] if not full else [0, 10, 7, 5, 4, 3, 2]
    for n in range(1, max(limits) + 1):
        trees = list(shapes(n))
        assert len(trees) == (0, 1, 1, 1, 2, 3, 6, 11, 23, 47, 106)[n]
        for adj in trees:
            for m in range(1, len(limits)):
                if n <= limits[m]:
                    a, b = direct(adj, m)
                    boards += 1
                    states += a
                    moves += b
    for n in range(1, 129):
        path = tree(((v, v + 1) for v in range(n - 1)), n)
        for m in range(1, 33):
            starts = corridor(n, m)
            assert [i + 1 for i, x in enumerate(opening_scores(path, m)) if x == 1] == starts
            assert bool(starts) == (n >= m and n % (m + 1) != m - 1)
    # Large stars and paths expose quadratic rerooting or recursive traversal.
    n = 100_000
    star = tree(((0, v) for v in range(1, n)), n)
    assert opening_scores(star, 3) == [2] + [1] * (n - 1)
    path = tree(((v, v + 1) for v in range(n - 1)), n)
    assert [i + 1 for i, x in enumerate(opening_scores(path, 4)) if x == 1] == corridor(n, 4)
    print(f"{boards} products, {states:,} positions, {moves:,} moves. "
          "All replies and counts agree. 4,096 corridors and two large trees passed.")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true", help="add larger brute-force cases")
    main(parser.parse_args().full)
