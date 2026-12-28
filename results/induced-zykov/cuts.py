"""Finite cross-check of both endpoint cut inequalities, independent of the flow code.

Every row subset is tested with the full double-cover minimum, including
the intersecting cuts eliminated in the proof. This is a diagnostic only.
"""

from itertools import product


def all_cuts(x, y, target, label):
    a = len(x)
    total = 0
    # Directly minimize each column's sink-or-crossing cost.
    # Unselected and selected columns are treated in exactly the same way.
    for row in product((0, 1), repeat=2 * a):
        p = sum(v * b for v, b in zip(x, row))
        q = sum(v * b for v, b in zip(y, row[a:]))
        left = sum(t * b for t, b in zip(target, row))
        right = 0
        for i in range(a):
            other = q - y[i] * row[a + i]
            right += min(target[i], x[i] * other)
            right += min(target[i + a], y[i] * (other + p - x[i] * row[i]))
        if left > right:
            raise ValueError((label, x, y, target, row, left, right))
        total += 1
    return total


def audit(limit=14, max_parts=5):
    count = 0
    for a in range(3, max_parts + 1):
        for s in range(a, limit + 1):
            for h in range(s, limit + 1):
                # First row has size s, second has size h. Endpoints here
                # include odd degree sums, as fractional feasibility requires.
                x = sorted([s // a + int(i < s % a) for i in range(a)])
                y = sorted([h // a + int(i < h % a) for i in range(a)], reverse=True)
                demand = [u * (u - 1) for u in x] + [v * (s - 1) for v in y]
                count += all_cuts(x, y, demand, "dense complement")
                if h <= s + 1:
                    k = (s + h + a - 1) // a
                    d0 = k - 1 + int(a * k - s - h == 1)
                    left = [d0 + 1 - u - v for u, v in zip(x, y)]
                    target = [m * left[i % a] for i, m in enumerate(x + y)]
                    count += all_cuts(x, y, target, "low")
    return count


if __name__ == "__main__":
    print(audit(30, 7), "double-cover cut inequalities verified.")
