# Every winning opening in four-row LinkStones

[One more column](eightfold.png) · [All winning squares](openings.png) · [Illustrated proof](openings.pdf) · [How the automaton works](SCAN.md) · [Find a winning move](scan.py)

[Try the puzzle](puzzle.png) · [See the answer](answer.png) · [Illustrated note](note.pdf) · [Proof](PROOF.md) · [Lean](lean/Audit.lean) · [Prior work](STATUS.md)

**Who wins on a rectangle with four rows and any number of columns?**
The second player wins with one or two columns. With three or more the
first player wins, and two fixed squares cover every length. No single
square does.

## The game

Take one square anywhere. Then alternate turns. On your turn take one
or more empty squares, each sharing a side with a square occupied **before
your turn began**. Either player's stones count. The last player to move
wins. The edges of the board do not wrap around.

## One more column

On a 4 × 8 board, just four starting squares win. On a 4 × 9 board, 32
win. **Adding one column multiplies the number by eight** whenever you
go from $5k+3$ to $5k+4$ columns. For example, the jump from 2,028 to
2,029 columns is from 812 to 6,496 winning openings.

![All winning openings in a repeating five-column block, grouped by the last digit of the width](openings.png)

The [full table](SCAN.md#a-rule-for-every-square) tells you which squares
win. A [103-state automaton](lean/machine.txt) determines the outcome of
every later position too. For example, run `python -B scan.py 010000`
to find a winning reply to a top-row opening in the second column of a
six-column board. Each digit gives the occupied rows in one column, with
values 1, 2, 4 and 8 from top to bottom.

## Look at the last digit

Count from the top left. **A** is in row 1, column 2. **B** is in row 2,
column 4. For any width of at least three, pick B if the width ends in
1, 2, 6 or 7. Otherwise pick A.

```text
       1  2  3  4  5  6
    1  ·  A  ·  ·  ·  ·  …
    2  ·  ·  ·  B  ·  ·  …
    3  ·  ·  ·  ·  ·  ·  …
    4  ·  ·  ·  ·  ·  ·  …
```

| Width | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Which of A and B win? | A | Both | A | B | B | A | Both | A | B | B |

The pattern repeats every five columns. At width three B is off the
board. At widths ending in 4 or 9 either choice wins. This pair of squares is enough to determine a winning first move.

For example, on a board with 2,027 columns only B wins among these two.
If you open at A, your opponent can win by taking the top left corner.
With 2,028 columns only A wins among the pair. Against B, taking the
square immediately to its right is a winning reply.

## Why two are necessary

At width three only the top and bottom squares of the middle column win.
At width six both lose. Against either opening the second player can take
its left and right neighbors together. Thus no coordinate fixed relative
to the top left works on all widths from three onward.

## The question

Hiromi Oginuma and Masato Shinoda give the [rules](https://arxiv.org/pdf/2612.31793v1#page=2)
and study boards up to three rows. They leave the general rectangular
problem for four or more rows in [Section 6](https://arxiv.org/pdf/2612.31793v1#page=12).
The [complete classification](SCAN.md) settles every opening and every
subsequent legal position on four rows.

Will Hamlin with OpenAI Codex, 29 December 2026. See the
[literature check](STATUS.md) for scope and limitations. No claim of
priority or external peer review is made.

## Check it

Run these commands from this directory. The first two use just Python
3.10 or newer. The last also needs Lean 4.33.1 with `leanchecker`.
No mathlib installation is needed.

```sh
python -B verify.py
python -B -m unittest test_check
python -B replay.py --recheck --negative
```

The [automaton proof](lean/OpeningMap.lean) and [opening count](lean/OpeningCount.lean)
use 1,140 cases to cover all widths. An [independent verifier](scan.py)
checks the table, compares ordinary minimax through width four and
requires rejection of a wrong outcome. Run `python -B discover.py` to
regenerate the automaton in memory and compare every entry.

The [Python verifier](verify.py) includes the scan and checks a family of 108 patterns on sets
of squares. It also plays out lengths one to four directly. The
[tests](test_check.py) compare the reductions with plain game recursion
on every three-coloring of the eight squares in a 4 × 2 board.

The [Lean proof](lean/FourRows.lean) uses a separate family of 240
oriented patterns. It builds in a temporary directory, audits the
axioms of [the results](lean/Audit.lean), replays the compiled modules
and requires kernel rejection of an illegal reply and a wrong final bit. Pass `--bin PATH` to locate the toolchain if needed.
The [proof guide](PROOF.md) explains both strategies and the induction
that makes these finite checks sufficient.
