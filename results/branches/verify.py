"""Independent exhaustive search on labeled, shared-root game trees."""

from functools import cache
from pathlib import Path
from runpy import run_path

direct = run_path(str(Path(__file__).resolve().parents[1] / "zeckendorf" / "verify.py"))["direct"]


def strip(row):
    while row and row[-1] == 0:
        row.pop()
    return tuple(row)


def options(state):
    """Branch boxes use paper indices 2,3,..., with a single separate root."""
    root, *rows = state
    for b, row in enumerate(rows):
        if root >= 2:
            out = [*row, 0]
            out[0] += 1
            yield ("C", 1, b), (root-2, *rows[:b], strip(out), *rows[b+1:])
        for j, num in enumerate(row):
            if num >= 2:
                out = [*row, 0]
                out[j] -= 2
                out[j+1] += 1
                if j >= 2:
                    out[j-2] += 1
                yield ("S", j+2, b), (root + int(j < 2), *rows[:b], strip(out), *rows[b+1:])
            prev = row[j-1] if j else root
            if num and prev:
                out = [*row, 0]
                out[j] -= 1
                out[j+1] += 1
                if j:
                    out[j-1] -= 1
                yield ("C", j+2, b), (root - int(j == 0), *rows[:b], strip(out), *rows[b+1:])


@cache
def solve(state):
    """Find length and every labeled move multiset, including all ties."""
    best = 0
    vectors = {()}
    for move, child in options(state):
        length, tails = solve(child)
        if length+1 < best:
            continue
        if length+1 > best:
            vectors = set()
            best = length+1
        vectors.update(tuple(sorted((move, *tail))) for tail in tails)
    return best, vectors


def expected(m, one, pattern):
    out = set()
    for p in range(m):
        for q in range(m) if pattern else [p]:
            changed = False
            vector = []
            for a, i in one:
                b = p
                if (a, i) == ("C", 1) and not changed:
                    b = q
                    changed = True
                vector.append((a, i, b))
            out.add(tuple(sorted(vector)))
    return out


def example():
    for b in (0, 1):
        state = (7, (), ())
        moves = [("C", 1, 0)]*3 + [("S", 2, 0), ("C", 1, 0),
                                   ("S", 2, 0), ("S", 3, 0), ("C", 1, b)]
        for a in moves:
            state = dict(options(state))[a]
        assert not list(options(state))
        assert state == [(0, (1, 0, 1), ()), (0, (0, 0, 1), (1,))][b]
        assert len(moves) == solve((7, (), ()))[0] == 8


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    example()
    states = starts = 0
    for m, bound in [(2, 28), (3, 22), (4, 18), (5, 15)]:
        solve.cache_clear()
        mixed = []
        for n in range(bound+1):
            length, mono = solve((n, ()))
            [vector] = mono
            one = [(tag, i) for tag, i, _ in vector]
            lazy, _, _, turns = direct(n, 1, 1)
            pattern = lazy[:4] == (0, 1, 0, 1)
            top, found = solve((n,) + ((),)*m)
            assert top == length == turns
            assert found == expected(m, one, pattern), (n, m, found)
            assert len(found) == (1 if n < 2 else m*m if pattern else m)
            if any(len({b for _, _, b in moves}) > 1 for moves in found):
                mixed.append(n)
            starts += 1
        seen = solve.cache_info().currsize
        print(f"{m} branches through {bound} units, {seen} states, mixed starts {mixed}")
        states += seen
    print(starts, "starts and", states, "cached states across the four runs")
    solve.cache_clear()


if __name__ == "__main__":
    main()
