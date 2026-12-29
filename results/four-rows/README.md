# Two squares suffice for four-row LinkStones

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
board. At widths ending in 4 or 9 either choice wins. Other squares can
win too. The theorem gives a complete classification for A and B.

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
This settles the four-row outcome. The other dimensions remain a
separate question.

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

The [Python verifier](verify.py) checks a family of 108 patterns on sets
of squares. It also plays out lengths one to four directly. The
[tests](test_check.py) compare the reductions with plain game recursion
on every three-coloring of the eight squares in a 4 × 2 board.

The [Lean proof](lean/FourRows.lean) uses a separate family of 240
oriented patterns. It builds in a temporary directory, audits the
axioms of [the results](lean/Audit.lean), replays the compiled modules
and checks that changing an answer to an illegal move makes the kernel
reject the proof. Pass `--bin PATH` to locate the toolchain if needed.
The [proof guide](PROOF.md) explains both strategies and the induction
that makes these finite checks sufficient.
