"""Independent small-board check. Derive all values from the legal options."""


def table(amax, bmax, cmax):
    g = []
    for a in range(amax + 1):
        g.append([])
        for b in range(bmax + 1):
            g[a].append([])
            for c in range(cmax + 1):
                reached = {g[i][b][c] for i in range(a)}
                for i in range(a + 1):
                    reached.update(g[i][j][c] for j in range(b))
                    reached.update(g[i][b][:c])
                v = 0
                while v in reached:
                    v += 1
                g[a][b].append(v)
    return g


def check(g):
    total = 0
    for a, slab in enumerate(g):
        for c in range(len(slab[0])):
            full = True
            for b, row in enumerate(slab):
                v = row[c]
                if a == 0 and v != b ^ c:
                    raise ValueError(("plain Nim", b, c, v))
                if v > a + b + c:
                    raise ValueError(("height", a, b, c, v))
                full &= v == a + b + c
                m = 1 << b.bit_length()
                r = c % m
                need = (1 << r.bit_length()) - r if r else 0
                p = 1 << (r.bit_length() - 1) if r else 0
                if full != (a >= need):
                    raise ValueError(("threshold", a, b, c, v, need))
                if full != (slab[p][c] == a + p + c):
                    raise ValueError(("witness", a, b, c, p))
                if not full and slab[p][c] != a + c - p:
                    raise ValueError(("exact drop", a, b, c, p))
                if min(r, m - r) <= a and not full:
                    raise ValueError(("Conjecture 3", a, b, c))
                total += 1
    return total


def main():
    g = table(16, 31, 95)
    n = check(g)
    examples = {(1, 4, 20): 17, (6, 8, 41): 39, (7, 8, 41): 56,
                (10, 16, 53): 47, (11, 16, 53): 80}
    for (a, b, c), v in examples.items():
        if g[a][b][c] != v:
            raise ValueError((a, b, c, v, g[a][b][c]))
    print(f"Verified {n:,} initial segments by direct mex, including all five examples.")


if __name__ == "__main__":
    main()
