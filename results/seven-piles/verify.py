"""Independent legal-move tests for the two largest piles. No Lean dependency."""
from functools import cache
from itertools import accumulate, combinations, combinations_with_replacement, product


def need(ok, detail):
    if not ok:
        raise AssertionError(detail)


def moves(x, sizes):
    for n in sizes:
        for pick in combinations(range(len(x)), n):
            if x[pick[0]] == 0:
                continue
            # Keep physical indices. Sort only after actually removing counters.
            y = list(x)
            for i in pick:
                y[i] -= 1
            yield pick, tuple(sorted(y))


@cache
def loss(x):
    sizes = (2,) if len(x) == 7 else (1, 2)
    return not any(loss(y) for _, y in moves(x, sizes))


def phase(x):
    a, b, c, d, e = x
    if a % 2 == 0 and b % 2 == c % 2 and d % 2 == e % 2:
        return 1 + (b + d) % 2
    if a % 2 and a == d and e % 2 == 0:
        return 2
    if a % 2 and (c - b) % 2 and (e - d) % 2:
        return 3 + (d - c) % 2
    return 0


def predict(x):
    a, b, c, d, e, f = x
    t = phase(x[:5])
    if t <= 2:
        return t == 1 + f % 2
    q, s = c - b, e - d
    root = a, a, a + q, a + q, a + q + s
    return loss((*root, sum(root) - 3)) == (f % 2 == (d - c) % 2)


def check_local(gaps):
    x = tuple(accumulate(gaps))
    t = phase(x)
    one = {phase(y) for _, y in moves(x, (1,))}
    two = {phase(y) for _, y in moves(x, (2,))}
    if t == 0:
        need((one - {0}) or {1, 2} <= two, x)
        return
    need(one <= {0} and two <= {0, t + 1 if t % 2 else t - 1}, x)
    if t >= 3:
        a, b, c, d, e = x
        for _, (i, j, k, u, v) in moves(x, (2,)):
            if phase((i, j, k, u, v)):
                need((i, k - j, v - u) == (a, c - b, e - d), x)
    if not two - {0}:
        need(all(n % 2 == 0 for n in x) or
             (t >= 3 and gaps[1] == gaps[3] == 0), x)


def tiny(x):
    n, e, f = sum(x[:4]), x[4], x[5]
    return ((n, e % 2, f % 2) in {(0, 0, 0), (1, 1, 1), (3, 1, 0), (4, 0, 1)}
            or (n == 4 and f == 1))


def main():
    for r in product(range(4), repeat=5):
        check_local(r)
    print("All 1,024 local tests passed.")
    counts = [0, 0, 0, 0]
    for x in combinations_with_replacement(range(16), 6):
        p = loss(x)
        if x[3] <= 1:
            need(tiny(x) == p, x)
            counts[0] += 1
        if sum(x[:5]) <= x[5] + 3:
            need(predict(x) == p == loss((*x[:5], x[5] + 2)), x)
            counts[1] += 1
            if phase(x[:5]) > 2:
                counts[2] += 1
    need(loss((1,) * 6) and not loss((1,) * 5 + (3,)), "threshold")
    for x in combinations_with_replacement(range(10), 7):
        if x[6] >= sum(x[:6]):
            need(loss(x) == loss(x[:6]), x)
            counts[3] += 1
    print("Checked %d binary-prefix, %d large (%d using a root), %d projected." %
          tuple(counts))

    # Here the direct game tree keeps all seven piles, even when g is huge.
    for prefix, answer in [((3, 3, 3, 3), set()),
                           ((1, 1, 1, 9), {(0, 3), (1, 3), (2, 3)})]:
        x = (*prefix, 10, 21, 43)
        options = list(moves(x, (2,)))
        good = {i for i, y in options if loss(y)}
        need(len(options) == 21 and good == answer and loss(x) == (not good), x)
        print(x, "winning pairs (1-based)", sorted((i+1, j+1) for i, j in good))
    print("Seven piles verified.")


if __name__ == "__main__":
    main()
