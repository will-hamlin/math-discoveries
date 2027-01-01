"""Finite states for four-row Chomp with c at most a fixed cutoff.

At time b a live cell (c,d) stores the previous second-row replies as a
bit set of gaps a-b. A dead cell has a permanent first-row reply. The
output is the unique gap for a losing board, or -1 if no a works.
"""

DEAD = -1


def step(state, cutoff, first=False):
    """Compute all outcomes at b and construct the state at b+1."""
    following, outcomes = [], []
    third = [0]
    for c, row in enumerate(state):
        # At b=0 only, the first-row length must still be positive.
        fourth = int(first)
        advance, hits = [], []
        for d, old in enumerate(row):
            if old == DEAD:
                advance.append(DEAD)
                hits.append(DEAD)
                continue
            free = ~(old | third[d] | fourth)
            bit = free & -free
            hits.append(bit.bit_length() - 1)
            # A zero gap gives a permanent reply. Otherwise rebase on b+1.
            advance.append(DEAD if bit == 1 else (old | bit) >> 1)
            third[d] |= bit
            fourth |= bit
        following.append(tuple(advance))
        outcomes.append(tuple(hits))
        # A third-row cut from d>c also reduces the fourth row to c.
        third.append(third[-1])
    if len(following) <= cutoff:
        # A new pair c=b+1 inherits the histories at (b,min(d,b)).
        last = following[-1]
        following.append(last + (last[-1],))
    return tuple(following), tuple(outcomes)


def orbit(cutoff, limit=500):
    """Exact equality of tuples is required to close the cycle."""
    state = ((0,),)
    seen, outputs = {}, []
    for b in range(limit + 1):
        if b >= max(cutoff, 1):
            if state in seen:
                return seen[state], b - seen[state], outputs
            seen[state] = b
        state, column = step(state, cutoff, first=(b == 0))
        outputs.append(column)
    raise ValueError("No return within the limit")


def minimum_period(word):
    n = len(word)
    return next(t for t in range(1, n + 1)
                if all(x == word[(i + t) % n] for i, x in enumerate(word)))


def profile(cutoff):
    start, length, outputs = orbit(cutoff)
    bands = [frozenset(g for g in col[cutoff] if g >= 0)
             for col in outputs[start:]]
    return start, length, minimum_period(bands)


if __name__ == "__main__":
    print("c   return starts   state period   extension period")
    for c in range(14):
        t, p, k = profile(c)
        print(f"{c:2} {t:15} {p:14} {k:18}")
