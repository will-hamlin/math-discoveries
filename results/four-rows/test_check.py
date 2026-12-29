"""Regression tests for the set-based checker and its reductions."""

import unittest
from collections import Counter
from functools import cache
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory

import scan
import verify as v


def touching(x, y):
    row, col = divmod(x, 4)
    other, idx = divmod(y, 4)
    return abs(row - other) + abs(col - idx) == 1


@cache
def raw(w, b):
    """Literal recursion without any game reductions, including unreachable states."""
    items = tuple(b)
    for choice in range(1, 1 << len(b)):
        m = frozenset(cell for i, cell in enumerate(items) if choice >> i & 1)
        exposed = frozenset(y for y in w if any(touching(x, y) for x in m))
        if not raw(w - exposed, (b - m) | exposed):
            return True
    return False


class TestFourRows(unittest.TestCase):
    def test_grid(self):
        for x in v.block(8):
            for y in v.block(8):
                self.assertEqual(y in v.adj(x), touching(x, y))

    def test_subsets(self):
        source = v.cells(0x6494)
        result = [sum(1 << i for i in sub) for sub in v.subsets(source)]
        self.assertEqual(result, sorted(set(result), reverse=True))
        self.assertEqual(len(result), 2 ** len(source))
        self.assertEqual(result[-1], 0)

    def test_all_three_colorings(self):
        for colors in product(range(3), repeat=8):
            w = frozenset(j for j, c in enumerate(colors) if c == 1)
            b = frozenset(j for j, c in enumerate(colors) if c == 2)
            actual = raw(w, b)
            if not v.clean(w, b):
                self.assertTrue(actual)
            x, y, _ = v.trim(w, b, v.NONE)
            self.assertEqual(raw(x, y), actual)
            for u in w:
                end = (w | b) & v.adj(u)
                if len(end) == 1 and end <= w:
                    self.assertEqual(raw(w - {u} - end, b), actual)

    def test_direct_openings(self):
        self.assertEqual(
            [v.direct(n) for n in range(1, 5)], [set(), set(), {4, 7}, set(range(16))]
        )

    def test_catalog(self):
        self.assertEqual(
            v.check(),
            Counter(
                rows=108,
                instances=211,
                attacks=16391,
                responses=7296,
                spares=9095,
                leaf_pairs=47,
                attachments=370,
            ),
        )

    def test_missing_and_illegal_replies(self):
        lines = (v.HERE / "replies.txt").read_text().splitlines()
        with TemporaryDirectory() as work:
            book = Path(work) / "damaged.txt"
            words = lines[0].split()
            for damaged in [
                words[:-1],
                ["0", *words[1:]],
                ["10000000000", *words[1:]],
                words + ["1"],
            ]:
                book.write_text(" ".join(damaged) + "\n")
                with self.assertRaisesRegex(ValueError, "Row 1"):
                    v.check(book=book)

    def test_overlapping_masks(self):
        with self.assertRaisesRegex(ValueError, "Malformed template"):
            v.build_lookup([(v.block(1), v.cells(1), v.NONE)])
        with self.assertRaisesRegex(ValueError, "Malformed template"):
            v.build_lookup([(v.block(1), v.cells(16), v.cells(32))])


class TestAutomaton(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.machine = scan.read_table()

    def test_counts(self):
        for k in range(15):
            expected = (6 * k, 8 * k, 4 * k, 2 * (k + 1), 16 * (k + 1))
            for w, value in enumerate(expected):
                n = 5 * k + w
                actual = sum(
                    not scan.outcome(self.machine, (0,) * i + (1 << r,) + (0,) * (n-i-1))
                    for i in range(n) for r in range(4)
                )
                self.assertEqual(actual, value)

    def test_total_and_empty(self):
        self.assertIsNone(scan.reply(self.machine, (15, 15)))
        for invalid in [(), (0, 0), (16,), (1, 0, 1), (1, 4)]:
            with self.assertRaises(ValueError):
                scan.outcome(self.machine, invalid)

    def test_replies(self):
        self.assertEqual(scan.reply(self.machine, (0, 1, 0, 0, 0, 0)), (1, 0, 1, 0, 0, 0))
        for n, x, a, b in [(2027, 1, 1, 0), (2028, 3, 2, 4)]:
            word = [0] * n
            word[x] = a
            self.assertTrue(scan.outcome(self.machine, word))
            word[b] = a
            self.assertFalse(scan.outcome(self.machine, word))

    def test_table_mutation(self):
        changed = list(self.machine)
        first = changed[0][1]
        changed[first] = changed[first][:-1] + (1 - changed[first][-1],)
        with self.assertRaisesRegex(ValueError, "at 1$"):
            scan.prove_kernel(changed)


if __name__ == "__main__":
    unittest.main()
