"""Finite comparisons of the two sides of the deletion theorem.

These checks stay inside a box, including all moves to smaller positions.
Only the theorem in Lean passes from the deletions to all heights.
"""

from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "setnim-covers"))
from classify import obstruction  # noqa: E402


def games(n):
    """Antichains of minimal forbidden sets, with all singleton moves legal."""
    def choose(prefix, candidates):
        yield prefix
        for j, s in enumerate(candidates):
            yield from choose(prefix + (s,), [t for t in candidates[j+1:] if s & t != s])

    yield from choose((), sorted(
        (s for s in range(1 << n) if s.bit_count() >= 2), key=int.bit_count
    ))


def outcomes(n, h, legal):
    """Ordinary minimax, unrestricted except by the actual pile heights."""
    lost = set()
    for x in product(range(h+1), repeat=n):
        for y in lost:
            if any(a < b for a, b in zip(x, y)):
                continue
            if legal[sum(1 << i for i, a in enumerate(x) if a != y[i])]:
                break
        else:
            lost.add(x)
    return lost


def shift(x, mask):
    return tuple(t + (mask >> i & 1) for i, t in enumerate(x))


def peak(x, y, legal, h):
    """Can some positive uniform lift of x in the box move to y?"""
    diff = tuple(b-a for a, b in zip(x, y))
    t = max(diff)
    if t <= 0 or t+max(x) > h:
        return False
    support = sum(1 << i for i, d in enumerate(diff) if d < t)
    return bool(support and legal[support])


def compare(n, h, forbidden):
    full = (1 << n)-1
    legal = [all(s & f != f for f in forbidden) for s in range(1 << n)]
    lost = outcomes(n, h, legal)
    bd = [x for x in lost if min(x) == 0]
    sep = not legal[full] and not any(
        peak(x, y, legal, h) for x in bd for y in bd if x != y
    )
    points = list(product(range(h+1), repeat=n))

    def passes(m, i=None):
        for x in points:
            if i is not None and x[i]:
                continue
            y = shift(x, m)
            if max(y) <= h and ((x in lost) != (y in lost)):
                return False
        return True

    if sep != passes(full):
        raise AssertionError(("separation", n, forbidden))
    rigid = True
    if sep:
        for s in range(1, full):
            a = all(passes(s ^ full if s >> i & 1 else s, i) for i in range(n))
            # In the truncated box test both complementary shifts explicitly.
            if a != (passes(s) and passes(full ^ s)):
                raise AssertionError(("coloring", n, forbidden, s))
            if a:
                rigid = False
    locally_additive = all(
        obstruction([frozenset(j for j in range(n) if f >> j & 1)
                     for f in forbidden if not (f >> i & 1)]) is None
        for i in range(n)
    )
    if locally_additive and (sep and rigid) != (forbidden == (full,)):
        raise AssertionError(("additive deletions", n, forbidden))
    return len(points), locally_additive


def pentagon(h):
    legal = [v.bit_count() < 2 or any(
        v == (1 << i) + (1 << ((i+1) % 5)) for i in range(5)
    ) for v in range(32)]
    lost = outcomes(5, h, legal)
    predicted = set()
    for m in range(h+1):
        for a in range(h-m+1):
            for b in range(h-m-a+1):
                v = (m+a+b, m, m+a, m+b, m)
                predicted.update(v[k:] + v[:k] for k in range(5))
    if lost != predicted:
        raise AssertionError(("pentagon", lost ^ predicted))
    # For every proper split, try each orientation inside the box.
    for s in range(1, 31):
        if not any(max(y := shift(x, s)) <= h and y not in lost for x in lost):
            raise AssertionError(("undetected split", s))
    return len(lost)


def main():
    count = size = applicable = 0
    for n in range(1, 5):
        for forbidden in games(n):
            points, ok = compare(n, 4, forbidden)
            count += 1
            size += points
            applicable += ok
    if count != 126:
        raise AssertionError(count)
    print(f"Checked separation and the applicable coloring tests on {count} games, "
          f"{size:,} positions. {applicable} have all deletions additive.")
    print(f"Pentagon at heights 0 to 5: {pentagon(5)} losses. "
          "Each of the 30 proper nonempty directions fails.")


if __name__ == "__main__":
    main()
