"""Sanity checks using coordinates and ordinary play on a partially filled board."""

from functools import cache
import lzma
from pathlib import Path
import struct
import tempfile
import unittest

import check
import openings


def grid_edges(index: int) -> int:
    r, c = divmod(index, 8)
    return sum(1 << j for j in range(64) if abs(j // 8 - r) + abs(j % 8 - c) == 1)


EDGES = [grid_edges(i) for i in range(64)]


def all_choices(available):
    take = available
    while take:
        yield take
        take = (take - 1) & available


@cache
def ordinary_win(stones):
    # Literal board rule, with no simplification.
    legal = sum(1 << i for i in range(64)
                if not (stones >> i & 1) and EDGES[i] & stones)
    return any(not ordinary_win(stones | move) for move in all_choices(legal))


@cache
def reduced_win(pattern):
    if pattern is None:
        return True
    return any(not reduced_win(check.move(pattern, move))
               for move in all_choices(pattern[1]))


class TestCertificate(unittest.TestCase):
    def test_grid(self):
        for i in range(64):
            self.assertEqual(check.adjacent(1 << i), EDGES[i])

    def test_symmetries(self):
        for code in range(8):
            image = [openings.transform_index(i, code) for i in range(64)]
            self.assertEqual(sorted(image), list(range(64)))
            for i in range(64):
                self.assertEqual(openings.transform(EDGES[i], code), EDGES[image[i]])

    def test_puzzle(self):
        a1, b1, a2, c3 = (1 << i for i in (0, 1, 8, 18))
        stones = check.FULL ^ (a1 | b1 | a2 | c3)
        playable = check.adjacent(stones) & ~stones
        self.assertEqual(playable, b1 | a2 | c3)
        legal = list(all_choices(playable))
        self.assertEqual(len(legal), 7)
        self.assertEqual([m for m in legal if not ordinary_win(stones | m)], [c3])
        for move in legal:
            dest = stones | move
            self.assertEqual((dest | check.adjacent(dest)) == check.FULL, move != c3)

    def test_opening_classes(self):
        # Specify the diagram literally, separately from the distance formula.
        grid = ["W......W", ".WWWWWW.", ".WW..WW.", ".W.WW.W.",
                ".W.WW.W.", ".WW..WW.", ".WWWWWW.", "W......W"]
        expected = {1 << i for i, ch in enumerate("".join(grid)) if ch == "W"}
        self.assertEqual(len(expected), 32)
        seen = set()
        rows = {q for q, _ in check.records(openings.TABLE)}
        known = {(openings.transform(w, k), openings.transform(b, k))
                 for w, b in rows for k in range(8)}
        for name, answers in openings.STARTS.items():
            index = 8*(int(name[1])-1) + "ABCDEFGH".index(name[0])
            self.assertEqual(openings.square(name), 1 << index)
            reply = sum(openings.square(a) for a in answers)
            self.assertEqual(reply.bit_count(), len(answers))
            self.assertFalse(reply & ~EDGES[index])
            orbit = set()
            for k in range(8):
                first = openings.transform(1 << index, k)
                second = openings.transform(reply, k)
                self.assertIn(check.position(first | second), known)
                self.assertEqual(first in expected, not answers)
                orbit.add(first)
            self.assertFalse(orbit & seen)
            seen.update(orbit)
        self.assertEqual(seen, {1 << i for i in range(64)})

    def test_split_rows(self):
        count = split_count = choices = replies = 0
        for q, answers in check.records(openings.TABLE):
            count += 1
            parts = openings.split(q)
            if not parts:
                choices += (1 << q[1].bit_count()) - 1
                replies += len(answers)
                continue
            split_count += 1
            self.assertFalse(answers)
            (w1, b1), (w2, b2) = parts
            self.assertEqual((w1 | w2, b1 | b2), q)
            self.assertFalse((w1 | b1) & (w2 | b2))
            self.assertTrue(b1 and (w2 or b2))
            for i in range(64):
                if (w1 | b1) >> i & 1:
                    self.assertFalse(EDGES[i] & w2)
                if (w2 | b2) >> i & 1:
                    self.assertFalse(EDGES[i] & w1)
        self.assertEqual((count, split_count), (6165, 3502))
        self.assertEqual((choices, replies), (11896593, 1124646))

    def test_diagram(self):
        rows = dict(check.records(check.CERTIFICATE))
        a1, b1, c1, a2, b2, a3 = (1 << i for i in [0, 1, 2, 8, 9, 16])
        root = check.position(a1)
        self.assertEqual(root[1], a2 | b1)
        self.assertEqual(rows[root], (a3 | b2 | c1, b2, b2))
        for move, reply in zip(all_choices(root[1]), rows[root], strict=True):
            q = check.move(check.move(root, move), reply)
            self.assertEqual(q, check.position(a1 | move | reply))
            self.assertIn(q, rows)

    def test_all_corner_endings(self):
        # Exhaust all 4,096 fillings of a 3 by 4 corner, with the rest occupied.
        corner = sum(1 << (8*r+c) for r in range(3) for c in range(4))
        fillings = [0, *all_choices(corner)]
        self.assertEqual(len(set(fillings)), 4096)
        for empty in fillings:
            stones = check.FULL ^ empty
            pattern = check.position(stones)
            self.assertEqual(ordinary_win(stones), reduced_win(pattern),
                             f"Disagreement with empty mask {empty:016x}")
            if pattern is not None and pattern[1]:
                parts = openings.split(pattern)
                if parts:
                    self.assertEqual(ordinary_win(stones), any(map(reduced_win, parts)))

    def test_openings_rejects_illegal_reply(self):
        data = bytearray(lzma.decompress(openings.TABLE.read_bytes()))
        offset = 8
        while offset < len(data):
            _, _, size = struct.unpack_from("<3Q", data, offset)
            offset += 24
            if size:
                break
        self.assertLess(offset, len(data))
        self.assertGreater(struct.unpack_from("<Q", data, offset)[0], 0)
        struct.pack_into("<Q", data, offset, 0)
        with tempfile.TemporaryDirectory() as tmp:
            bad = Path(tmp) / "bad.xz"
            bad.write_bytes(lzma.compress(data, preset=0))
            with self.assertRaisesRegex(ValueError, "Illegal move"):
                openings.verify_all(bad)

    def test_rejects_illegal_reply(self):
        data = bytearray(lzma.decompress(check.CERTIFICATE.read_bytes()))
        # Zero out the first explicit reply, keeping the rest of the table intact.
        self.assertGreater(struct.unpack_from("<Q", data, 24)[0], 0)
        struct.pack_into("<Q", data, 32, 0)
        with tempfile.TemporaryDirectory() as tmp:
            bad = Path(tmp) / "bad.xz"
            bad.write_bytes(lzma.compress(data, preset=0))
            with self.assertRaisesRegex(ValueError, "Illegal move"):
                check.verify(bad)


if __name__ == "__main__":
    unittest.main()
