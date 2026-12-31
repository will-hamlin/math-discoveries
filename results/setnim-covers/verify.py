"""Cross-check the cover algorithm against literal play and all circuit sums."""

from itertools import combinations, product
from math import comb

from classify import minimal_nonfaces, obstruction


def games(n):
    """Enumerate every antichain of sets of size at least two."""
    sets = [frozenset(s) for k in range(2, n + 1) for s in combinations(range(n), k)]

    def extend(chosen, candidates):
        yield chosen
        for i, f in enumerate(candidates):
            allowed = [g for g in candidates[i + 1:] if not f < g]
            yield from extend(chosen + (f,), allowed)

    return extend((), sets)


def valid_move(x, y, fs):
    if x == y or any(a < b for a, b in zip(x, y)):
        return False
    changed = {i for i, (a, b) in enumerate(zip(x, y)) if a != b}
    return all(not f <= changed for f in fs)


def sums(n, r, fs):
    seen = {(0,) * n}
    todo = list(seen)
    while todo:
        x = todo.pop()
        for f in fs:
            y = tuple(t + (i in f) for i, t in enumerate(x))
            if max(y) <= r and y not in seen:
                seen.add(y)
                todo.append(y)
    return seen


def direct(n, r, fs):
    losing = set()
    for x in product(range(r + 1), repeat=n):
        # Lexicographic order places every strictly smaller option first.
        if not any(valid_move(x, y, fs) for y in losing):
            losing.add(x)
    return losing


def check(n, fs, literal):
    r = max(map(len, fs), default=0)
    bad = obstruction(fs)
    if bad:
        a, b, sub = bad
        x, y = [tuple(c[i] for i in range(n)) for c in (a, b)]
        if len(sub) > r or max(x) > r or not valid_move(x, y, fs):
            raise ValueError(("bad certificate", fs, bad))
        # Membership of both ends checked independently by subtraction.
        for z in (x, y):
            if not decomposes(z, fs):
                raise ValueError(("bad endpoint", fs, z))
    if literal:
        made = sums(n, r, fs)
        if (direct(n, r, fs) == made) != (bad is None):
            raise ValueError(("literal mismatch", n, fs))
        if any(valid_move(x, y, fs) for x in made for y in made) != bool(bad):
            raise ValueError(("move mismatch", n, fs))
    return bad is None


def decomposes(x, fs):
    if not any(x):
        return True
    i = next(i for i, v in enumerate(x) if v)
    return any(
        decomposes(tuple(t - (j in f) for j, t in enumerate(x)), fs)
        for f in fs if i in f and all(x[j] for j in f)
    )


def main():
    counts = []
    for n in range(1, 6):
        total = yes = 0
        for fs in games(n):
            total += 1
            yes += check(n, fs, literal=n <= 4)
        counts.append((total, yes))
    # Antichains containing neither the empty set nor any singleton.
    dedekind = [2, 3, 6, 20, 168, 7581]
    for n, (total, _) in enumerate(counts, 1):
        predicted = dedekind[n] - 1 - sum(
            comb(n, k) * (counts[k-1][0] if k else 1) for k in range(n)
        )
        if total != predicted:
            raise ValueError((n, total, predicted))
    print("Games by size (all, generated)", counts)
    if obstruction(minimal_nonfaces(range(3), [{0}, {1}, {2}])) is None:
        raise ValueError("the triangle of forbidden pairs must fail")
    for r in range(3, 18):
        rim = frozenset(range(r))
        legs = [frozenset([i, r+i, 2*r]) for i in range(r)]
        a, b, _ = obstruction([rim] + legs)
        if a[2*r] != r or sum(b.values()) != r or set(b) != rim:
            raise ValueError(("sharpness", r))
    print("Verified all games through four piles by literal play, all failure")
    print("certificates through five and the sharp family through r = 17.")


if __name__ == "__main__":
    main()
