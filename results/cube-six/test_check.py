"""Cross-check the cube replay against sets of six-bit strings."""

from itertools import combinations
from pathlib import Path
import random
import tempfile
import unittest

import verify as v
from prepare import insert_orbit, transform_letters

VERTICES = frozenset(range(64))
NEIGHBORS = {
    i: frozenset(j for j in VERTICES if (i ^ j).bit_count() == 1)
    for i in VERTICES
}


def adjacent(cells):
    return frozenset().union(*(NEIGHBORS[i] for i in cells))


def encode(cells):
    return sum(1 << i for i in cells)


def direct(hidden, playable, move):
    exposed = adjacent(move) & hidden
    remaining = hidden - exposed
    front = (playable - move) | exposed
    return encode(remaining) if front <= adjacent(remaining) else None


class TestCube(unittest.TestCase):
    def test_moves_use_the_old_board(self):
        taken = {0, 32, 8}
        playable = adjacent(taken) - taken
        self.assertTrue({16, 4, 2, 1, 40} <= playable)
        self.assertNotIn(20, playable)
        self.assertEqual(v.border(encode(taken)), encode(playable))

    def test_all_openings_and_legal_third_choices(self):
        targets = set(v.pictures())
        ways = 0
        for start in VERTICES:
            units = NEIGHBORS[start]
            ball = units | {start}
            for k in range(1, 7):
                for choice in combinations(units, k):
                    second = set(choice)
                    playable = adjacent(second | {start}) - second - {start}
                    extra = playable - ball
                    self.assertTrue(extra)
                    self.assertTrue(units - second <= playable)
                    for i in extra:
                        self.assertIn(encode(ball | {i}), targets)
                        ways += 1
        self.assertEqual(ways, 64 * 720)

    def test_every_clean_challenge_in_small_rows(self):
        rows = v.read_masks(v.HERE / "positions.txt")
        for w in rows[:4]:
            hidden = frozenset(v.bits(w))
            playable = adjacent(hidden) - hidden
            isolated = hidden - adjacent(hidden)
            safe = sorted(playable - adjacent(isolated))
            actual = {}
            for size in range(1, len(safe)+1):
                for move in combinations(safe, size):
                    result = direct(hidden, playable, set(move))
                    if result is not None:
                        actual[encode(move)] = result
            self.assertEqual(dict(v.challenges(w)), actual)

    def test_every_puzzle_move(self):
        hidden = frozenset(i for i in VERTICES if i.bit_count() >= 3)
        playable = frozenset(i for i in VERTICES if i.bit_count() == 2)
        self.assertEqual(encode(hidden), v.PUZZLE)
        self.assertEqual(encode(playable), v.border(v.BALL))
        count = spare = 0
        b = encode(playable)
        for k in range(1, 16):
            for items in combinations(playable, k):
                expected = direct(hidden, playable, set(items))
                self.assertEqual(v.play(v.PUZZLE, b, encode(items)), expected)
                spare += expected is None
                count += 1
        self.assertEqual((count, spare), (32767, 26653))

    def test_recovery(self):
        rng = random.Random(731)
        for w in v.read_masks(v.HERE / "positions.txt") + v.read_masks(v.HERE / "additional.txt"):
            hidden = frozenset(v.bits(w))
            playable = adjacent(hidden) - hidden
            b = encode(playable)
            for _ in range(80):
                m = b & rng.getrandbits(64)
                if not m:
                    continue
                t = direct(hidden, playable, set(v.bits(m)))
                self.assertEqual(v.play(w, b, m), t)
                if t is not None:
                    self.assertEqual(v.move_to(w, b, t), m)

    def test_relabelings(self):
        root = v.read_masks(v.HERE / "positions.txt")[-1]
        pool = {}
        insert_orbit(pool, root, 1)
        self.assertEqual(set(pool), set(v.orbit(root, list(v.coordinate_maps()))))
        self.assertEqual(len(pool), 960)
        for bit, lo, hi in transform_letters():
            def change(x):
                return ((x & lo) << bit) | ((x & hi) >> bit) | (x & ~(lo | hi))
            for i in VERTICES:
                self.assertEqual(change(change(1 << i)), 1 << i)
                self.assertEqual(change(encode(NEIGHBORS[i])), v.near(change(1 << i)))

    def test_reject_corruption(self):
        with tempfile.TemporaryDirectory() as name:
            path = Path(name) / "bad.txt"
            path.write_text("0\n", encoding="ascii")
            with self.assertRaisesRegex(ValueError, "Invalid hidden mask"):
                v.read_masks(path)
            path.write_text("1\n", encoding="ascii")
            with self.assertRaisesRegex(ValueError, "Wrong position"):
                v.verify(path)
        root = v.read_masks(v.HERE / "positions.txt")[-1]
        _, state = next(v.challenges(root))
        with self.assertRaisesRegex(ValueError, "No reply"):
            v.options(root, set())(state)


if __name__ == "__main__":
    unittest.main()
