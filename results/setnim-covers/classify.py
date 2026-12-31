"""Classify a SetNim game from its minimal forbidden pile sets.

Example with three independent piles:
    python classify.py ab bc ac

Each character names a different pile. The library functions also accept
arbitrary hashable names. Unlisted piles cannot affect the decision.
"""

from argparse import ArgumentParser
from collections import Counter
from itertools import combinations


def obstruction(circuits):
    """Return (start, target, initial cover) for a failure, else None.

    Start and target are sums of circuit indicators. The subtraction
    start - target is a nonzero legal move. The third component records
    the circuits chosen at the start.
    """
    family = tuple(map(frozenset, circuits))
    if any(not f for f in family) or any(
        a <= b or b <= a for a, b in combinations(family, 2)
    ):
        raise ValueError("Use a family of distinct nonempty minimal sets")

    for f in family:
        others = [g for g in family if g != f and g & f]
        for size in range(2, min(len(f), len(others)) + 1):
            for cover in combinations(others, size):
                counts = Counter(i for g in cover for i in g)
                if not f <= counts.keys():
                    continue
                # Minimality requires each chosen set to cover a private point of f.
                if any(not any(counts[i] == 1 for i in g & f) for g in cover):
                    continue
                rest = counts - Counter(f)
                for g in family:
                    if g <= rest.keys():
                        t = min(rest[i] for i in g)
                        rest -= Counter({i: t for i in g})
                if rest:
                    return counts, counts - rest, cover
    return None


def minimal_nonfaces(vertices, facets):
    """Convert maximal legal supports to minimal forbidden sets for small games."""
    vertices = tuple(vertices)
    facets = [frozenset(g) for g in facets]
    circuits = []
    for k in range(1, len(vertices) + 1):
        for f in map(frozenset, combinations(vertices, k)):
            if not any(f <= g for g in facets) and not any(g <= f for g in circuits):
                circuits.append(f)
    return circuits


def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("circuits", nargs="*", help="minimal forbidden sets, e.g. ab bc ac")
    cli.add_argument("--facets", action="store_true", help="supply maximal legal sets instead")
    args = cli.parse_args()
    vertices = sorted(set("".join(args.circuits)))
    fs = minimal_nonfaces(vertices, args.circuits) if args.facets else args.circuits
    failure = obstruction(fs)
    if not failure:
        print("Yes. Losing positions are exactly sums of circuit indicators.")
        return
    start, target, cover = failure
    print("No. Here is a legal move between two sums of circuit indicators.")
    print("Start with", " + ".join("".join(sorted(f)) for f in cover))
    for name, row in (("piles", vertices), ("from", start), ("to", target)):
        print(name.ljust(6), " ".join(str(i if name == "piles" else row[i]) for i in vertices))


if __name__ == "__main__":
    main()
