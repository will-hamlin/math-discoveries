"""Replay strip strategies directly on sets of cells in a four-row grid."""

from collections import Counter
from functools import cache, lru_cache
from itertools import product
from pathlib import Path

HERE = Path(__file__).resolve().parent
NONE = frozenset()


def require(test, message):
    if not test:
        raise ValueError(message)


def cells(mask):
    require(mask >= 0, "Masks must be nonnegative")
    return frozenset(i for i in range(mask.bit_length()) if mask >> i & 1)


def block(n):
    return frozenset(range(4 * n))


def col(i):
    return frozenset(range(4 * i, 4 * i + 4))


@cache
def adj(i):
    return frozenset(
        [i + 4, i - 4] + ([i - 1] if i % 4 else []) + ([i + 1] if i % 4 < 3 else [])
    )


@lru_cache(120000)
def near(s):
    return NONE.union(*(adj(i) for i in s))


def clean(w, b):
    return b <= near(w)


def shift(s, n):
    return frozenset(i + 4 * n for i in s)


def anchor(q):
    offset = min(q[0] | q[1]) // 4
    return tuple(shift(s, -offset) for s in q)


def width(q):
    return max(q[0] | q[1]) // 4 + 1


def sides(q):
    w, _, e = q
    return col(0) <= w - e, col(width(q) - 1) <= w - e


def expand(q, left, right):
    w, b, e = q
    i = width(q) + left
    return (
        block(left) | shift(w, left) | shift(block(right), i),
        shift(b, left),
        shift(e, left),
    )


def boards(q):
    l, r = sides(q)
    for x, y in product((0, 5) if l else (0,), (0, 5) if r else (0,)):
        study = expand(q, x, y)
        fixed = (col(0) if x else NONE) | (col(width(study) - 1) if y else NONE)
        yield study, fixed


def build_lookup(rows):
    """Index allowable translations, reflections and full five-column additions."""
    require(
        rows and all(len(q) == 3 and q[0] for q in rows), "Empty or malformed family"
    )
    index = set()
    limit = max(width(q) + 10 for q in rows)
    for q in rows:
        w, b, e = q
        require(
            not w & b and e <= w and clean(w, b) and anchor(q) == q,
            "Malformed template",
        )
        l, r = sides(q)
        room = (limit - width(q)) // 5
        for a in range(room + 1 if l else 1):
            for c in range(room + 1 - a if r else 1):
                large = expand(q, 5 * a, 5 * c)
                n = width(large)
                for rev, flip in product(range(2), repeat=2):

                    def move(i, n=n, rev=rev, flip=flip):
                        x, y = divmod(i, 4)
                        return (n - 1 - x if rev else x) * 4 + (3 - y if flip else y)

                    result = tuple(frozenset(move(i) for i in s) for s in large)
                    index.add(result)
    return index


def trim(w, b, e):
    traps = w - near(w)
    return w - traps, b - near(traps), e - traps


def singles(w, b):
    return NONE.union(*(adj(i) & w for i in b if len(adj(i) & w) == 1))


def reduce_position(w, b, e, lock, stats):
    while True:
        require(clean(w, b), "A response hands back a spare")
        w, b, e = trim(w, b, e)
        require(lock <= w and not lock & e, "An extensible end was spoiled")
        if not b | e:
            return w, b, e
        forbid = e
        for x in {min(w | b) // 4, max(w | b) // 4}:
            if col(x) <= w:
                forbid = forbid | col(x)
        for u in sorted(w - forbid):
            live = adj(u) & (w | b)
            if len(live) == 1 and live <= w - forbid:
                require(not live & singles(w, b), "Removed a protected neighbor")
                w = w - live - {u}
                stats["leaf_pairs"] += 1
                break
        else:
            return w, b, e


def pieces(w, b):
    """Connected pieces ignoring mark-to-mark edges."""
    pending = w | b
    while pending:
        queue = [next(iter(pending))]
        found = set(queue)
        while queue:
            i = queue.pop()
            for j in adj(i) & pending:
                if j not in found and (i in w or j in w):
                    found.add(j)
                    queue.append(j)
        yield w & found, b & found
        pending -= found


def ready(index, lock, q, stats):
    """Allow cuts across shared marks. The first side protects their endpoints."""

    def matches(w, b, e):
        if not (e or b):
            return True
        available = e - singles(w, b)
        if lock & available:
            return False
        return anchor((w, b, available)) in index

    def joined(w, b, e):
        for v, t in pieces(w, b):
            ports = e & v
            if matches(v, t, ports):
                continue
            for u, _ in pieces(v, NONE):
                if u == v:
                    return False
                touching = t & near(u)
                shared = touching & near(v - u)
                local = ports & u | near(shared) & u
                if matches(u, touching - shared, local) and joined(
                    v - u, t - touching, ports - u
                ):
                    stats["attachments"] += 1
                    break
            else:
                return False
        return True

    return joined(*q)


def subsets(s):
    # Descending order of the binary encoding, including the empty set.
    items = sorted(s, reverse=True)
    for flags in product((True, False), repeat=len(items)):
        yield frozenset(i for i, yes in zip(items, flags) if yes)


def check_sample(study, lock, line, index, stats):
    """Loop over ordinary attacks and their additional exposures at ports."""
    w, b, e = study
    require(not e & singles(w, b), "The certificate double-counts a singleton")
    require(not lock & (b | e | near(b)), "First move reaches the growing end")
    responses = iter(() if line == "-" else line.split())
    stats["instances"] += 1
    for m in subsets(b):
        x = near(m) & w
        for p in subsets(e - x):
            if not m | p:
                continue
            stats["attacks"] += 1
            exposed = x | p
            v = w - exposed
            t = (b - m) | exposed
            if not clean(v, t):
                stats["spares"] += 1
                continue
            stats["responses"] += 1
            token = next(responses, None)
            require(token is not None, "No reply given")
            r = cells(int(token, 16))
            require(r and r <= t, "Reply is empty or unavailable")
            y = near(r) & v
            nxt = reduce_position(v - y, (t - r) | y, e & (v - y), lock, stats)
            require(
                ready(index, lock, nxt, stats), "Reply fails to return to the family"
            )
    require(next(responses, None) is None, "Unexpected extra reply")


def read_rows(path):
    return [
        tuple(cells(int(h, 16)) for h in line.split())
        for line in path.read_text().splitlines()
    ]


def check(patterns=HERE / "patterns.txt", book=HERE / "replies.txt"):
    rows = read_rows(patterns)
    stats = Counter(rows=len(rows))
    index = build_lookup(rows)
    lines = iter(book.read_text().splitlines())
    for k, q in enumerate(rows, 1):
        for study, lock in boards(q):
            line = next(lines, None)
            require(line is not None, "Incomplete book")
            try:
                check_sample(study, lock, line, index, stats)
            except ValueError as exc:
                raise ValueError(f"Row {k}, width {width(study)}: {exc}") from exc
    require(next(lines, None) is None, "Unexpected extra line")
    check_openings(index)
    return stats


def check_openings(index):
    """Each nonzero reply certifies that the selected opening loses."""
    # Number the cells 4*column + row, both zero-based. A is cell 4 and B is 13.
    # Five extensible base cases per choice. The remaining short cases are separate.
    roots = (
        (4, 4, (), True),
        (5, 4, (), True),
        (6, 4, (0, 8), True),
        (7, 4, (0,), True),
        (8, 4, (), True),
        (6, 13, (), True),
        (7, 13, (), True),
        (8, 13, (17,), True),
        (9, 13, (), True),
        (10, 13, (14,), True),
        (5, 13, (14,), False),
        (6, 7, (3, 11), False),
    )
    for n, start, response, grows in roots:
        occupied = frozenset([start])
        b = near(occupied) & block(n)
        w = block(n) - b - occupied
        reply = frozenset(response)
        require(reply <= b, "Illegal second move")
        exposed = near(reply) & w
        nxt = (w - exposed, (b - reply) | exposed, NONE)
        lock = col(n - 1) if grows else NONE
        require(
            not lock & (occupied | b | exposed),
            "Opening or reply reaches a growing end",
        )
        stats = Counter()
        base = reduce_position(*nxt, lock, stats)
        require(
            ready(index, lock, base, stats),
            f"Missing opening proof for length {n}, cell {start}",
        )
    for n, expected in [(1, set()), (2, set()), (3, {4, 7}), (4, set(range(16)))]:
        require(direct(n) == expected, f"Incorrect result for 4 by {n}")


def direct(n):
    """No reductions. Use occupied squares alone to check every opening."""
    whole = block(n)

    @cache
    def win(taken):
        free = whole - taken
        marked = free & near(taken)
        return any(choice and not win(taken | choice) for choice in subsets(marked))

    return {j for j in whole if not win(frozenset({j}))}


if __name__ == "__main__":
    from scan import verify_machine

    verify_machine()
    counts = check()
    print("Verified four-row strategy", dict(counts))
    print("Checked all openings directly on lengths 1 through 4.")
