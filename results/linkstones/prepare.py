"""Expand the reply certificate for the standalone Lean kernel check."""

import argparse
import struct
from pathlib import Path

from check import Pattern, verify


class LeanData:
    """The file is only a proof hint. Lean checks coverage and each chosen reply."""

    def __init__(self, output):
        self.output = output

    def begin(self, q: Pattern):
        self.white, self.border = q
        self.lane = 1 << self.border.bit_count()
        self.targets: dict[Pattern, int] = {}
        self.entries = []

    def skip(self):
        self.lane -= 1

    def record(self, reply: int, result: Pattern):
        self.lane -= 1
        destination = self.targets.setdefault(result, len(self.targets))
        self.entries.append((self.lane, reply, destination))

    def end(self, proven: dict[Pattern, int]):
        if self.lane != 1:
            raise ValueError("Unexpected lane count")
        self.output.write(struct.pack("<4Q", self.white, self.border, len(self.targets),
                                      len(self.entries)))
        for white, border in self.targets:
            index = proven[white, border] if border else 0
            self.output.write(struct.pack("<2Q", index, white if not index else 0))
        for record in reversed(self.entries):
            self.output.write(struct.pack("<3Q", *record))

    def finish(self, root):
        print(f"Opening theorem is row {root}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    with args.output.open("xb") as stream:
        verify(export=LeanData(stream))
