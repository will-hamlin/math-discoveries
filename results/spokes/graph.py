"""Add any number of leaves at a chosen vertex of a small graph."""
import argparse
from dataclasses import dataclass


@dataclass(frozen=True)
class Cycle:
    values: tuple
    onset: int
    period: int
    holes: tuple

    def value(self, s):
        if s < 0:
            raise ValueError("Leaf counts must be nonnegative")
        if s < self.onset:
            return self.values[s]
        k, r = divmod(s - self.onset, self.period)
        return self.values[self.onset+r] + k*self.period


def finish(values, a, p):
    """Reduce a certified cycle to its least period and earliest onset."""
    delta = [v-s for s, v in enumerate(values)]
    block = delta[a:a+p]
    d = next(j for j in range(1, p+1)
             if p % j == 0 and block[j:] == block[:-j])
    while a and delta[a-1] == delta[a-1+d]:
        a -= 1
    start = values[a:a+d]
    # Every residue occurs exactly once in the first period of the tail.
    if len({x % d for x in start}) != d:
        raise ValueError("Cycle violates injectivity")
    missing = {y for x in start for y in range(x % d, x, d)}
    missing.difference_update(values[:a])
    if len(missing)*d != sum(delta[a:a+d]):
        raise ValueError("Wrong mean displacement")
    return Cycle(tuple(values[:a+d]), a, d, tuple(sorted(missing)))


def moves(edges, root):
    """For each core mask, identify allowed deletions and which can take leaves."""
    incident = {}
    for i, edge in enumerate(edges):
        for v in edge:
            incident[v] = incident.get(v, 0) | (1 << i)
    root_edges = incident.get(root, 0)
    for mask in range(1 << len(edges)):
        choices = set()
        for at in incident.values():
            active = mask & at
            sub = active
            while sub:
                choices.add((mask ^ sub, (sub & ~root_edges) == 0))
                sub = (sub - 1) & active
        yield tuple(sorted(choices))


def solve(edges, root=0, limit=None):
    """Compute a certified cycle. The state space grows exponentially in edges."""
    edges = tuple(frozenset(edge) for edge in edges)
    if any(len(edge) != 2 for edge in edges) or len(set(edges)) != len(edges):
        raise ValueError("Use distinct edges with two different endpoints")
    choices = list(moves(edges, root))
    width = sum(root not in edge for edge in edges)
    history = [0]*len(choices)
    snapshots, values = {}, []
    s = 0
    while True:
        if s >= width:
            state = tuple(history)
            if state in snapshots:
                a = snapshots[state]
                return finish(values, a, s-a)
            snapshots[state] = s
        if limit is not None and s >= limit:
            raise ValueError(f"No repeated state by {limit} added leaves")
        # Each bit represents a value relative to max(0, s-width).
        # By the lower bound every smaller value is already an option.
        now = []
        for mask, submoves in enumerate(choices):
            used = history[mask]
            for sub, joint in submoves:
                used |= history[sub] if joint else now[sub]
            bit = (used+1) & ~used
            now.append(bit)
            history[mask] |= bit
        values.append(max(0, s-width) + now[-1].bit_length()-1)
        if s >= width:
            history = [mask >> 1 for mask in history]
        s += 1


def parse_edge(name):
    try:
        a, b = name.split("-")
        return int(a), int(b)
    except ValueError:
        raise argparse.ArgumentTypeError("Use vertex numbers, for example 0-1")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("leaves", type=int, help="number of new leaves")
    parser.add_argument("edges", type=parse_edge, nargs="*", help="existing edges such as 0-1")
    parser.add_argument("--root", type=int, default=0, help="attachment vertex, default 0")
    parser.add_argument("--limit", type=int, help="stop if no repeat by this leaf count")
    args = parser.parse_args()
    try:
        cycle = solve(args.edges, args.root, args.limit)
        v = cycle.value(args.leaves)
    except ValueError as e:
        parser.error(str(e))
    print(f"With {args.leaves:,} added leaves, the value is {v:,}. "
          f"Player {1 if v else 2} wins.")
    print(f"Least additive period {cycle.period} from {cycle.onset} leaves.")
    print("Values missed for every leaf count:", cycle.holes or "none")


if __name__ == "__main__":
    main()
