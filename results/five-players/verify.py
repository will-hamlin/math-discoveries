"""Check the complete five-player tables and all unbounded-start certificates."""

from functools import cache
from itertools import combinations
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent
PAIRS = tuple(combinations(range(5), 2))
BOUND = {1: 14, 2: 30, 3: 69}
CUTOFF = {1: 11, 2: 28, 3: 62}


def require(test, reason):
    if not test:
        raise ValueError(reason)


def moves(a, k):
    """All (move, position) pairs, numbering the ones as box zero."""
    for i, amount in enumerate(a):
        if amount >= 2:
            b = [*a, 0]
            b[i] -= 2
            b[i+1] += 1
            if i >= k:
                b[max(0, i-k-1)] += 1
            while not b[-1]:
                b.pop()
            yield ('split', i), tuple(b)
    for i in range(1, len(a)):
        b = [*a, 0]
        for j in range(max(0, i-k), i+1):
            b[j] -= 1
        if i < k:
            b[0] -= 1
        if min(b) >= 0:
            b[i+1] += 1
            while not b[-1]:
                b.pop()
            yield ('combine', i), tuple(b)


def prefix(k):
    """Bit i means pair PAIRS[i] wins. Recurse over board and next seat."""
    mine = [sum(1 << i for i, p in enumerate(PAIRS) if t in p) for t in range(5)]

    @cache
    def small(a, t):
        some, every = 0, (1 << len(PAIRS)) - 1
        moved = False
        for _, child in moves(a, k):
            moved = True
            v = small(child, (t+1) % 5)
            some |= v
            every &= v
        if not moved:
            return mine[t-1]
        return every | (mine[t] & some)

    table = [small((n,), 0) for n in range(2, BOUND[k])]
    count = small.cache_info().currsize
    small.cache_clear()
    return table, count


def read():
    return json.loads((HERE / "certificates.json").read_text(encoding="utf-8"))


def rows(entry):
    return [(t, tuple(a)) for t, *a in entry["nodes"]]


def check_nodes(k, bound, nodes):
    require(type(bound) is int and 2 <= bound <= BOUND[k], 'Invalid starting bound')
    weights = [1]
    for i in range(1, 7):
        weights.append(sum(weights[max(0, i-k-1):]) + (i <= k))
    require(len(set(nodes)) == len(nodes), "Repeated node")
    require(nodes and nodes[0] == (0, (bound,)), "Wrong root")
    for t, a in nodes:
        require(1 <= len(a) <= 7 and a[-1] > 0, "Board width or trailing zero")
        require(all(type(v) is int and v >= 0 for v in (t, *a)), "Invalid count")
        require(sum(x*y for x, y in zip(a, weights)) == bound, "Wrong mass")


def formula(k, pair, nodes):
    """Infer every usable clause from the supplied nodes. IDs start at 1."""
    lookup = {row: i for i, row in enumerate(nodes, 1)}
    seen = {}
    yield (1,), ("root",)
    for i, (t, a) in enumerate(nodes, 1):
        for u, j in seen.setdefault(a, []):
            if all((s+t-u) % 5 not in pair for s in pair):
                yield (-i, -j), ("clash",)
        seen[a].append((t, i))
        if t % 5 in pair:
            # A larger start could enable extra moves if a[0] < 2.
            if a[0] < 2:
                continue
            options = list(moves(a, k))
            if options and all((t+1, b) in lookup for _, b in options):
                kids = tuple(lookup[t+1, b] for _, b in options)
                yield (-i, *kids), ("block", *(m for m, _ in options))
        else:
            for m, b in moves(a, k):
                if (t+1, b) in lookup:
                    yield (-i, lookup[t+1, b]), ("force", m)


def refute(clauses, goal):
    """Assume all literals of the goal false. Return a unit-propagation trace."""
    known = {-lit for lit in goal}
    trace = []
    while True:
        before = len(known)
        for i, clause in enumerate(clauses):
            if any(lit in known for lit in clause):
                continue
            rest = [lit for lit in clause if -lit not in known]
            if not rest:
                return trace + [(0, i)]
            if len(rest) == 1:
                known.add(rest[0])
                trace.append((rest[0], i))
        require(len(known) > before, f"Unit propagation stopped for {goal}")


def verify_tail(entry):
    k = entry["k"]
    pair = tuple(x-1 for x in entry["seats"])
    nodes = rows(entry)
    check_nodes(k, entry["start"], nodes)
    clauses, rules = map(list, zip(*formula(k, pair, nodes)))
    lemmas = entry["lemmas"]
    require(lemmas and lemmas[-1] == [], "Missing contradiction")
    proofs = []
    for line in lemmas:
        require(all(type(x) is int and 1 <= abs(x) <= len(nodes) for x in line),
                "Invalid variable")
        require(len({abs(x) for x in line}) == len(line), "Repeated variable")
        proofs.append(refute(clauses, line))
        clauses.append(tuple(line))
    return clauses, rules, proofs


def check_all(entries, verbose=True):
    expected = [(k, [a+1, b+1]) for k in BOUND for a, b in PAIRS]
    require([(e["k"], e["seats"]) for e in entries] == expected, "Missing case")
    boards = lemmas = states = 0
    for k, bound in BOUND.items():
        table, size = prefix(k)
        states += size
        for i, entry in enumerate(e for e in entries if e["k"] == k):
            wins = [n for n, mask in enumerate(table, 2) if mask >> i & 1]
            require(wins == entry["wins"], f"Wrong wins for {k}, {entry['seats']}")
            require(not wins or wins[-1] < entry["start"], "Claimed win in the tail")
            verify_tail(entry)
            boards += len(entry["nodes"])
            lemmas += len(entry["lemmas"])
        last = max(n for n, mask in enumerate(table, 2) if mask)
        require(last+1 == CUTOFF[k], "Wrong threshold")
        witnesses = [p for i, p in enumerate(PAIRS) if table[last-2] >> i & 1]
        require(witnesses == [(2, 3), (3, 4)], "Wrong sharpness witnesses")
        if verbose:
            print(f"k={k}: last small-team win {last}, certificate from {bound}.")
    if verbose:
        print(f"{states} board/turn states. All 30 cases verified.")
        print(f"{boards} certificate nodes, {lemmas} checked clauses including conflicts.")


if __name__ == "__main__":
    check_all(read())
