"""Check all 64 LinkStones openings using a table of losing patterns.

Python 3.10+. Run directly to verify and print the board. No search
program, external libraries or Lean installation are needed.
"""

from __future__ import annotations

import argparse
from pathlib import Path
import struct

from check import Pattern, adjacent, move, position, records, simplify
from prepare import LeanData

TABLE = Path(__file__).with_name("openings.xz")

# Each entry gives a first move and, if that opening loses, one winning answer.
# Columns and rows are zero-based here. The three reflections generate the board.
STARTS = {
    "A1": (), "B1": ("A1", "B2"), "C1": ("B1", "D1", "C2"),
    "D1": ("C1", "E1", "D2"), "B2": (), "C2": (), "D2": (),
    "C3": (), "D3": ("D2", "C3", "E3", "D4"), "D4": (),
}


def square(name: str) -> int:
    col, row = name
    return 1 << (8 * (int(row)-1) + ord(col)-ord("A"))


def transform_index(i: int, code: int) -> int:
    r, c = divmod(i, 8)
    if code & 1:
        c = 7-c
    if code & 2:
        r = 7-r
    if code & 4:
        r, c = c, r
    return 8*r+c


def transform(mask: int, code: int) -> int:
    out = 0
    while mask:
        bit = mask & -mask
        out |= 1 << transform_index(bit.bit_length()-1, code)
        mask ^= bit
    return out


def split(p: Pattern) -> tuple[Pattern, Pattern] | None:
    """Follow W-W and B-W edges starting from one playable square."""
    w, b = p
    x, y = 0, b & -b
    while True:
        more_w = x | (w & adjacent(x | y))
        more_b = y | (b & adjacent(more_w))
        if (x, y) == (more_w, more_b):
            break
        x, y = more_w, more_b
    if (x, y) == p:
        return None
    u, v = w ^ x, b ^ y
    if not (x | y) or (x | y) & adjacent(u) or (u | v) & adjacent(x):
        raise ValueError("Pieces have a common interaction")
    return (x, y), (u, v)


class Book:
    """Keep original rows, plus a reference for each reflected copy."""

    def __init__(self, stream):
        self.stream = stream
        self.proved: dict[Pattern, int] = {}
        self.sources: dict[Pattern, tuple[int, int]] = {}
        self.count = 0

    def known(self, p):
        return not p[1] or p in self.sources

    def emit(self, *words):
        if self.stream:
            self.stream.write(struct.pack(f"<{len(words)}Q", *words))

    def reference(self, p: Pattern) -> tuple[int, int]:
        w, b = p
        if not b:
            return 0, w
        if p not in self.sources:
            raise ValueError(f"Unproved pattern {p}")
        if p not in self.proved:
            old, code = self.sources[p]
            self.emit(w, b, 0, 2, old, code)
            self.count += 1
            self.proved[p] = self.count
        return self.proved[p], 0

    def register(self, p):
        self.count += 1
        self.proved[p] = self.count
        for code in range(8):
            image = transform(p[0], code), transform(p[1], code)
            self.sources.setdefault(image, (self.count, code))

    def combine(self, p, a, b):
        self.emit(*p, 0, 1, *self.reference(a), *self.reference(b))

    def finish(self, row):
        for q in row.targets:
            self.reference(q)
        if self.stream:
            # If every move creates a spare, the destination is never used.
            if not row.entries:
                row.entries.append((0, 0, 0))
                row.targets[(0, 0)] = 0
            row.end(self.proved)


def verify_all(file=TABLE, stream=None, verbose=False):
    book = Book(stream)
    seen = set()
    moves = replies = pieces = 0
    for q, answers in records(file):
        w, b = q
        if q in seen or not b or w & b or simplify(w, b) != q:
            raise ValueError(f"Invalid or duplicated row {q}")
        seen.add(q)
        parts = split(q)
        if parts:
            if answers:
                raise ValueError("Unexpected replies for a split pattern")
            book.combine(q, *parts)
            pieces += 1
        else:
            row = LeanData(stream)
            row.begin(q)
            take = b
            idx = 0
            while take:
                child = move(q, take)
                if child is None:
                    row.skip()
                else:
                    if idx >= len(answers):
                        raise ValueError(f"Missing reply after {take:x} at {q}")
                    reply = answers[idx]
                    dest = move(child, reply)
                    if dest is None or not book.known(dest):
                        raise ValueError(f"Unproved reply after {take:x} at {q}")
                    row.record(reply, dest)
                    idx += 1
                take = (take-1) & b
            if idx != len(answers):
                raise ValueError("Trailing replies")
            moves += (1 << b.bit_count()) - 1
            replies += idx
            book.finish(row)
        book.register(q)
        if verbose and len(seen) % 1000 == 0:
            print(f"Checked {len(seen):,} patterns", flush=True)

    wins = set()
    losses = set()
    roots = {}
    for name, answer in STARTS.items():
        first = square(name)
        response = sum(square(a) for a in answer)
        for code in range(8):
            opening = transform(first, code)
            reply = transform(response, code)
            if reply & opening or reply & ~adjacent(opening):
                raise ValueError(f"Illegal second move after {name}")
            p = position(opening | reply)
            if p is None or not book.known(p):
                raise ValueError(f"Opening uncovered after {name}, symmetry {code}")
            (losses if answer else wins).add(opening)
            if code == 0:
                roots[name] = book.reference(p)[0]
    if wins & losses or wins | losses != {1 << i for i in range(64)}:
        raise ValueError("The opening cases do not partition the board")
    if len(wins) != 32:
        raise ValueError("Unexpected count")
    for i in range(64):
        r, c = divmod(i, 8)
        a, b = sorted([min(r, 7-r), min(c, 7-c)])
        claimed = (a, b) == (0, 0) or (a > 0 and (a, b) != (2, 3))
        if claimed != (1 << i in wins):
            raise ValueError("The rule in the diagram disagrees with the proof")
    if verbose:
        print("IDs for Lean", roots, flush=True)
        print("Total including reflected patterns", book.count, flush=True)
    print(f"Verified {len(seen):,} patterns, including {pieces:,} independent splits.")
    print(f"{moves:,} nonempty choices. {moves-replies:,} give a spare. "
          f"{replies:,} have checked replies.")
    print("W wins for the opening player. A dot loses.")
    for r in reversed(range(8)):
        print(r+1, " ".join("W" if (1 << (8*r+c)) in wins else "." for c in range(8)))
    print("  A B C D E F G H")
    print("Exactly 32 of the 64 openings win.")
    return wins, roots, book.count


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--certificate", type=Path, default=TABLE)
    parser.add_argument("--verbose", action="store_true")
    parser.add_argument("--output", type=Path, help="write the hints for Lean to a new file")
    args = parser.parse_args()
    if args.output:
        with args.output.open("xb") as binary:
            verify_all(args.certificate, binary, True)
    else:
        verify_all(args.certificate, verbose=args.verbose)
