"""Independent, dependency-free checks for the eight-step rule and the sharp formula."""

from itertools import product
from math import lcm

JUMP = (11, 14, 12, 10, 14, 11, 14, 10)
CLOCKS = ((32, (0, 11, 21)), (24, (1, 15)), (40, (2, 14, 28)))


def require(ok, message):
    if not ok:
        raise ValueError(message)


def greedy(exclusions, seed, length):
    """Use only the original exclusion rule and the set of earlier values."""
    used = set(seed)
    require(len(used) == len(seed) and min(used, default=0) >= 0, "invalid seed")
    values = list(seed)
    least = 0
    for n in range(len(seed), length):
        while least in used:
            least += 1
        y = least
        forbidden = exclusions[n % len(exclusions)]
        while y in used or y - n in forbidden:
            y += 1
        used.add(y)
        values.append(y)
    return values


def primitive(word):
    """Length of the shortest repeating block of a nonempty cyclic word."""
    fail = [0] * len(word)
    for i in range(1, len(word)):
        j = fail[i-1]
        while j and word[j] != word[i]:
            j = fail[j-1]
        fail[i] = j + int(word[j] == word[i])
    p = len(word) - fail[-1]
    return p if len(word) % p == 0 else len(word)


def formula(n):
    running = sum(n % p in residues for p, residues in CLOCKS)
    require(running <= 1, "intersecting clocks")
    return n - 3 + running * JUMP[n % 8]


def witness():
    bans = [frozenset(range(-2, 11)) - {d-3} for d in JUMP]
    require(primitive(bans) == 8, "forcing period")
    observed = greedy(bans, [], 9600)
    require(observed == greedy(bans, [8], 9600), "seeded form")
    require(observed == [formula(n) for n in range(9600)], "clock formula")
    changes = [y-n for n, y in enumerate(observed)]
    require(primitive(changes) == 480, "period")
    require([i for i in range(480) if changes[i:i+3] == [8, 11, 9]] == [0],
            "repeat marker")
    # One finite certificate for all future clocks. Each scheduled successor
    # returns to the same orbit and each phase has a unique predecessor.
    require(sorted((i+d) % 8 for i, d in enumerate(JUMP)) == list(range(8)), "phases")
    for p, orbit in CLOCKS:
        for x, y in zip(orbit, orbit[1:] + (orbit[0] + p,)):
            require(x + JUMP[x % 8] == y and p % 8 == 0, "orbit step")
    triples = [(x, y, 13-x-y) for x, y in product(range(14), repeat=2) if x+y <= 13]
    printed = max(lcm(*(max(1, i) for i in t)) for t in triples)
    require(printed == 42 and 480 > printed * 8 and 480-1 > printed*8+7, "printed bounds")
    require(sharp(3, 11) == (60, (3, 4, 5)), "corrected bound")
    print("Eight phases, 9,600 direct terms, least period 480. Printed bound 336.")


def parts(budget, count, first=2):
    """Order and duplicate lengths cannot help the corrected maximum."""
    yield ()
    if count:
        for i in range(first, budget+1):
            for rest in parts(budget-i, count-1, i+1):
                yield (i,) + rest


def sharp(z, w):
    m = z+w
    return max([(m, ())] + [(lcm(*t), t) for t in parts(m-1, min(z, w))])


def cycles(z, w, lengths):
    """Rotate each consecutive group one place, with fixed padding phases."""
    p = z+w-1
    perm = list(range(p))
    seed = []
    start = 0
    remaining = z
    for j, d in enumerate(lengths):
        end = start + d
        perm[start:end] = list(range(start+1, end)) + [start]
        h = max(1, remaining + len(lengths) - 1 - j - (p-end))
        require(1 <= h < d, "too many occupied phases")
        seed.extend(range(start, start+h-1))
        seed.append(end-1)
        remaining -= h
        start = end
    seed.extend(range(start, start+remaining))
    require(len(seed) == z and max(seed) < p, "invalid cyclic seed")
    bans = [None] * p
    for i, j in enumerate(perm):
        bans[(z+i) % p] = frozenset(range(1-z, w)) - {p+j-i-z}
    return bans, seed


def construct(z, w):
    k, lengths = sharp(z, w)
    if k == z+w:
        return [frozenset(range(1-z, w))], []
    if z <= w:
        return cycles(z, w, lengths)
    # Transpose the periodic relation and use the first block of the inverse
    # as a seed. Every entry of the original seed is below p.
    bans, seed = cycles(w, z, lengths)
    p = len(bans)
    transposed = [frozenset(d for d in range(1-z, w) if -d in bans[(i+d) % p])
                  for i in range(p)]
    forward = greedy(bans, seed, 2*p+1)
    first = [forward.index(i) for i in range(p)]
    return transposed, first


def sweep(max_width=24):
    total = 0
    for m in range(2, max_width+1):
        for z in range(1, m):
            w = m-z
            k, _ = sharp(z, w)
            bans, seed = construct(z, w)
            p = len(bans)
            ext = set().union(*bans)
            require((min(ext), max(ext)) == (1-z, w-1), "incorrect band")
            require(primitive(bans) == p, "input has a shorter period")
            length = p*k
            base = 2*m + len(seed)
            table = greedy(bans, seed, base+2*length)
            tail = [table[n]-n for n in range(base, len(table))]
            require(primitive(tail) == length, f"construction failed for {(z, w, k)}")
            total += 1
    print(f"{total} sharp constructions checked by direct play for widths 2 to {max_width}.")


if __name__ == "__main__":
    witness()
    sweep()
