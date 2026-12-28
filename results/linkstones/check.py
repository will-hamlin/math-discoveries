"""Verify the corner opening from a small table of replies. Python 3.10+, no packages."""

from __future__ import annotations

import argparse
import lzma
import struct
from pathlib import Path

FULL = (1 << 64) - 1
CERTIFICATE = Path(__file__).with_name("replies.xz")
Pattern = tuple[int, int]  # (unreachable, playable) after hiding traps


def adjacent(cells: int) -> int:
    """All orthogonal neighbours. A1 is bit 0, B1 bit 1 and A2 bit 8."""
    return ((cells << 8) & FULL | cells >> 8
            | (cells & 0x7F7F7F7F7F7F7F7F) << 1 | (cells & 0xFEFEFEFEFEFEFEFE) >> 1)


def simplify(white: int, border: int) -> Pattern | None:
    touches_white = adjacent(white)
    if border & ~touches_white:
        return None  # The player to move has a spare, hence wins.
    traps = white & ~touches_white
    return white & ~traps, border & ~adjacent(traps)


def move(position: Pattern, take: int) -> Pattern | None:
    white, border = position
    if not take or take & ~border:
        raise ValueError(f"Illegal move {take:016x} from {position!r}")
    exposed = white & adjacent(take)
    return simplify(white ^ exposed, (border ^ take) | exposed)


def position(stones: int) -> Pattern | None:
    border = adjacent(stones) & ~stones
    return simplify(FULL ^ (stones | border), border)


def records(file: Path):
    """Little-endian 64-bit words. Row count, then white, border, reply count, replies."""
    data = lzma.decompress(file.read_bytes())
    count, = struct.unpack_from("<Q", data)
    offset = 8
    for _ in range(count):
        white, border, size = struct.unpack_from("<QQQ", data, offset)
        offset += 24
        if size > (len(data) - offset) // 8:
            raise ValueError("Truncated reply list")
        replies = struct.unpack_from(f"<{size}Q", data, offset)
        offset += size * 8
        yield (white, border), replies
    if offset != len(data):
        raise ValueError("Trailing data")


def verify(file: Path = CERTIFICATE, export=None, *, opening: int = 1) -> tuple[int, int, int]:
    """A row can use only already proved rows or positions with no live moves."""
    proven: dict[Pattern, int] = {}
    choices = answers = 0
    for q, replies in records(file):
        white, border = q
        if q in proven or not border or white & border or simplify(white, border) != q:
            raise ValueError(f"Invalid or duplicate pattern {q!r}")
        if export:
            export.begin(q)
        i = 0
        take = border
        while take:
            choices += 1
            after = move(q, take)
            if after is not None:
                if i >= len(replies):
                    raise ValueError(f"Missing reply in pattern {q!r}")
                reply = replies[i]
                result = move(after, reply)
                if result is None or (result[1] and result not in proven):
                    raise ValueError(f"Unproved reply in pattern {q!r} after {take:016x}")
                if export:
                    export.record(reply, result)
                i += 1
            elif export:
                export.skip()
            # Subtract one, then keep only set bits in the original border.
            take = (take - 1) & border
        if i != len(replies):
            raise ValueError(f"Extra replies in pattern {q!r}")
        if export:
            export.end(proven)
        answers += i
        proven[q] = len(proven) + 1

    if opening.bit_count() != 1 or not (0 < opening <= FULL):
        raise ValueError("The opening must be one stone on the board")
    root = position(opening)
    if root not in proven:
        raise ValueError("The requested opening is not certified")
    if export:
        export.finish(proven[root])
    return len(proven), choices, answers


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--certificate", type=Path, default=CERTIFICATE)
    args = parser.parse_args()
    n, moves, replies = verify(args.certificate)
    print(f"Verified {n:,} patterns and all {moves:,} nonempty active moves.")
    print(f"{moves - replies:,} give a spare. The other {replies:,} have checked replies.")
    print("A1 leaves a losing position. The first player wins on the 8 by 8 board.")


if __name__ == "__main__":
    main()
