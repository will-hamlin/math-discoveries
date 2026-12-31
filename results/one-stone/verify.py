"""Compare kernel rounds with the definition on every ordered DAG up to size six."""

from kernels import ladder, line, values


def literal(game, limit):
    rows = []
    for children in game:
        v = []
        for k in range(limit+1):
            options = set(v)
            for child in children:
                options.update(rows[child][:k+1])
            t = 0
            while t in options:
                t += 1
            v.append(t)
        rows.append(v)
    return rows


def graphs(n):
    for mask in range(1 << (n*(n-1)//2)):
        game = []
        for i in range(n):
            game.append(tuple(j for j in range(i) if mask >> j & 1))
            mask >>= i
        yield game


def main():
    total = binary = 0
    for n in range(1, 7):
        for game in graphs(n):
            v = literal(game, 4)
            assert v == values(game, 4)
            total += 1
            if all(row[0] <= 1 for row in v):
                binary += 1
                d = []
                for x, children in enumerate(game):
                    d.append(max((d[y]+1 for y in children), default=0))
                    assert v[x] == [line(k, d[x]) for k in range(5)]
    print("Checked", total, "numbered games including", binary, "binary games.")
    game = ladder(100)
    v = literal(game, 7)
    assert v == values(game, 7)
    for n in range(101):
        assert v[2*n+2] == [0, *range(n+3, n+10)]
        assert v[2*n+3] == [2, *range(n+3, n+10)]
    paths = literal([()] + [(i,) for i in range(130)], 129)
    for k in range(129):
        assert paths[k][:k+1] == paths[k+2][:k+1]
        assert paths[k][k+1] == 2*k+1 and paths[k+2][k+1] == 2*k+3
    print("Verified both ladder rows and 129 delayed counterexamples.")


if __name__ == "__main__":
    main()
