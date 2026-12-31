"""Selective values using only kernel selection on a finite acyclic game."""


def rounds(game):
    """Yield tuples of selected vertices. Each vertex lists earlier successors."""
    if any(y < 0 or y >= x for x, moves in enumerate(game) for y in moves):
        raise ValueError("number each follower before its parent")
    counts = [0] * len(game)
    while True:
        chosen = []
        for x, moves in enumerate(game):
            chosen.append(not any(chosen[y] and counts[y] <= counts[x] for y in moves))
        row = tuple(x for x, selected in enumerate(chosen) if selected)
        for x in row:
            counts[x] += 1
        yield row


def values(game, k):
    """Return the values for all vertices, with heap sizes 0 through k."""
    if k < 0:
        raise ValueError("negative heap")
    out = [[] for _ in game]
    if game:
        for t, selected in enumerate(rounds(game)):
            for x in selected:
                if len(out[x]) <= k:
                    out[x].append(t)
            if all(len(v) > k for v in out):
                break
    return out


def ladder(n):
    """Vertices 0 and 1 are the two base positions. A_j, B_j are 2j+2, 2j+3."""
    game = [(), (0,)]
    for j in range(n+1):
        game.append((1, *range(3, 2*j+2, 2)))
        game.append((0, 1, *range(2, 2*j+2, 2)))
    return game


def line(k, depth):
    return k + min(depth, k+(k+depth) % 2)


if __name__ == "__main__":
    for j, v in enumerate(values(ladder(10), 4)[2::2]):
        print("A", j, v)
