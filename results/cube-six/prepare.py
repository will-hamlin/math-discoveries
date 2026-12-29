"""Translate the losing masks to explicit moves for the Lean kernel.

For a normal run use replay.py, which writes this temporary data in a
fresh directory. No assertion or search result in Python is a Lean axiom.
"""

from collections import deque
from struct import pack

from verify import ALL, HERE, border, challenges, near, options, pictures, read_masks, setup


def transform_letters():
    """Six coordinate complements and five adjacent exchanges."""
    for code in range(11):
        bit = 1 << (code % 6)
        lo = hi = 0
        for i in range(64):
            if code < 6:
                j = i ^ bit
            elif bool(i & bit) != bool(i & (2 * bit)):
                j = i ^ (3 * bit)
            else:
                j = i
            if i < j:
                lo |= 1 << i
            if j < i:
                hi |= 1 << i
        yield bit, lo, hi


def insert_orbit(index, w, number):
    """Record a short generating word for each copy of a proved position."""
    if w in index:
        return
    letters = list(transform_letters())
    index[w] = number, ()
    todo = deque([w])
    while todo:
        a = todo.popleft()
        _, word = index[a]
        for code, (d, lo, hi) in enumerate(letters):
            y = ((a & lo) << d) | ((a & hi) >> d) | (a & ~(lo | hi))
            if y not in index:
                index[y] = number, word + (code,)
                todo.append(y)


def row(w, prior, *, allowed=frozenset()):
    """One column for each subset of the smaller enumeration domain."""
    b = border(w)
    active = b & ~near(w & ~near(w))
    exposed = w & near(active)
    mode = active.bit_count() > exposed.bit_count()
    domain = exposed if mode else active
    reply = options(w, prior, order=lambda t: (len(prior[t][1]), t))
    book = {m: reply(v) for m, v in challenges(w) if m not in allowed}
    # Different trial exposures can decode to the same move. A clean move
    # always occurs at least once, at its actual exposure.
    lanes = [(0, 0)] * (1 << domain.bit_count())
    x = domain
    for i in range(len(lanes) - 1, -1, -1):
        m = b & ~near(w ^ x) if mode else x
        lanes[i] = book.get(m, (0, 0))
        x = (x - 1) & domain
    return mode, domain, lanes


def prepare(stream, batch_bits=10):
    def emit(*values):
        stream.write(pack(f"<{len(values)}Q", *values))

    cold = read_masks(HERE / "positions.txt") + read_masks(HERE / "additional.txt")
    rows = [(0, w) for w in cold]
    # Case 5 follows from case 6 by the spare lemma.
    for k in (6, 1, 2, 3, 4):
        s = setup(k)
        rows.append((k, ALL ^ (s | border(s))))
    prior = {}
    emit(len(rows))
    for i, (k, w) in enumerate(rows, 1):
        allowed = set()
        if k:
            s = setup(k)
            allowed = {t ^ s for t in pictures() if s & t == s}
        mode, domain, lanes = row(w, prior, allowed=allowed)
        targets = sorted({t for r, t in lanes if t})
        names = {t: k for k, t in enumerate(targets, 1)}
        size = min(batch_bits, domain.bit_count())
        emit(w, 2*k + mode, domain, size, len(targets))
        for t in targets:
            source, word = prior[t]
            emit(t, source, len(word), *word)
        for start in range(0, len(lanes), 1 << size):
            part = lanes[start:start + (1 << size)]
            table = sorted({names[t] for r, t in part if t}) or [0]
            emit(len(table), *table)
            dest = {j: k for k, j in enumerate(table)}
            data = []
            for r, t in part:
                data.extend((r, dest[names[t]] if t else 0))
            emit(*data)
        print(f"Row {i:2}: {len(lanes):6} masks, {len(targets):4} destinations", flush=True)
        if not k:
            insert_orbit(prior, w, i)
