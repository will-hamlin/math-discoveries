"""Independently check both halves using fixed-width endgames and Boolean search.

No imports from verify.py, and no use of the certificate's learned clauses.
Requires Python 3.10 or newer. Run without -O for the shared transition checks.
"""

from functools import cache
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent
SPEC = spec_from_file_location("moves9", HERE.parent / "two-allies" / "rotations.py")
other = module_from_spec(SPEC)
SPEC.loader.exec_module(other)
SEATS = list(combinations(range(1, 6), 2))
TURN = [SEATS.index(tuple(sorted(((x-2) % 5 + 1, (y-2) % 5 + 1)))) for x, y in SEATS]


def padded(values):
    return tuple(values) + (0,)*(9-len(values))


def large_wins(k, bound):
    # Observe the game from the current player's seat. Win bits now refer to
    # the complementary team, and its membership rotates after every move.
    @cache
    def visit(board):
        children = [visit(y) for y in other.transitions(board, k)]
        if not children:
            return tuple(5 not in p for p in SEATS)
        return tuple((all if 1 in p else any)(v[r] for v in children)
                     for p, r in zip(SEATS, TURN))

    table = {n: visit(padded([n])) for n in range(2, bound)}
    count = visit.cache_info().currsize
    visit.cache_clear()
    return table, count


def satisfies(cnf):
    """Branch on a clause that the all-false assignment cannot satisfy."""
    while cnf:
        units = {next(iter(c)) for c in cnf if len(c) == 1}
        if frozenset() in cnf or any(-u in units for u in units):
            return False
        if not units:
            positive = [c for c in cnf if min(c) > 0]
            if not positive:
                return True
            clause = min(positive, key=len)
            return any(satisfies(cnf | {frozenset([x])}) for x in clause)
        opposite = {-x for x in units}
        cnf = {c-opposite for c in cnf if not c & units}
    return True


def independent_tail(k, bound, entry):
    # Phase is the index 0,...,4 of the next player. Repeat visits to
    # the same board in the same phase represent just one proposition.
    pair = entry["seats"]
    small = [i+1 in pair for i in range(5)]
    states = sorted({(padded(a), t % 5) for t, *a in entry["nodes"]})
    ids = {x: i for i, x in enumerate(states, 1)}
    cnf = {frozenset([ids[padded([bound]), 0]])}
    for (x, phase), item in ids.items():
        for q in range(phase):
            if (x, q) in ids and not any(small[(phase+d) % 5] and small[(q+d) % 5]
                                         for d in range(5)):
                cnf.add(frozenset([-item, -ids[x, q]]))
        next_phase = (phase+1) % 5
        children = [ids.get((y, next_phase)) for y in other.transitions(x, k)]
        if small[phase]:
            if x[0] >= 2 and children and None not in children:
                cnf.add(frozenset([-item, *children]))
        else:
            cnf.update(frozenset([-item, j]) for j in children if j is not None)
    if satisfies(cnf):
        raise ValueError(f"Inconclusive tail for k={k}, pair {pair}")
    return len(ids)


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    data = json.loads((HERE / "certificates.json").read_text(encoding="utf-8"))
    count = states = 0
    for k, bound in [(1, 14), (2, 30), (3, 69)]:
        table, n = large_wins(k, bound)
        count += n
        cases = [x for x in data if x["k"] == k]
        if [tuple(x["seats"]) for x in cases] != SEATS:
            raise ValueError("Missing seating")
        for i, case in enumerate(cases):
            if case["wins"] != [n for n in table if not table[n][i]]:
                raise ValueError("Prefix disagreement")
            if not 2 <= case["start"] <= bound:
                raise ValueError("Inconsistent starting bound")
            states += independent_tail(k, case["start"], case)
    print(f"{count} fixed-width boards, {states} board/phase pairs.")
    print("Independent prefix and all 30 unrestricted tails agree.")


if __name__ == "__main__":
    main()
