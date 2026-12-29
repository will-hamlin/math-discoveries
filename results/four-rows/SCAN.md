# From four wins to 32

[All openings](openings.png) · [Illustrated note](openings.pdf) · [Proof table](lean/machine.txt) · [Lean audit](lean/Audit.lean) · [Independent verifier](scan.py) · [Prior work](STATUS.md)

On a 4 × 8 board only four opening squares win. On a 4 × 9 board
32 win. This factor of eight holds every time the width grows from
$5k+3$ to $5k+4$. Here is the [picture](eightfold.png).

## A rule for every square

Count rows and columns from 1. Split the board into groups of five
columns, keeping the last group even if it is short. Read the column
numbers in this table **within each group**. Skip columns beyond the edge.

| Width | Winning columns in rows 1 and 4 | Winning columns in rows 2 and 3 | Total |
| --- | --- | --- | --- |
| $5k$ | 2 and 4 | 3 | $6k$ |
| $5k+1$ | 3 and 4 | 3 and 4 | $8k$ |
| $5k+2$ | 4 | 4 | $4k$ |
| $5k+3$ | 2 | none | $2(k+1)$ |
| $5k+4$ | 1 through 4 | 1 through 4 | $16(k+1)$ |

For the last two lines, the short group contributes as many winners as
a complete group. Adding one column changes each group from two winners
to 16. [Lean counts the winning cells](lean/OpeningCount.lean) in all
five cases. As a second consequence, **no opening in a column divisible
by five ever wins**.

The table also gives the winner at every width. No winning square exists
at widths one and two. For every larger width, either row 1 column 2 or
row 2 column 4 wins. A separate [strategy proof](PROOF.md) uses just those
two squares, including a proof that one fixed coordinate cannot suffice.

## A rule for every later position

The board has four rows. The opening takes one square. A later move
takes a nonempty set of empty squares that each share an edge with a
previously occupied square. Only stones present at the start of a turn
can offer that contact. The last move wins.

Read a position from left to right as a string of hexadecimal digits.
An occupied square in rows 1 through 4 contributes respectively 1, 2,
4 or 8 to its digit. For example, `010000` has one stone in the top
square of the second column.

The [103-row table](lean/machine.txt) is a deterministic finite automaton.
Start at row zero. Each row gives the 16 next rows for digits 0 through
f, followed by one bit. Read just the bit in the row where you finish.
A 1 means **the next player loses**. A 0 means the next player wins.
So a lone stone resulting in 1 is a winning opening.

The proof covers every board after the opening, even every intermediate
position after optimal or imperfect play. More generally, the nonempty
columns need only form a nonempty interval, with every two successive
nonempty columns having an occupied row in common. An opening has this
property. New columns can appear only next to the interval and must
share an occupied row with the old end column. Old intersections remain.
See [Interval.lean](lean/Interval.lean).

Try a position in this directory with

```sh
python -B scan.py 010000
```

The winning reply adds `101000`, the two horizontal neighbors. It leaves
`111000`. The [program](scan.py) keeps a cheapest path for each table row
and a flag saying whether any stone was added. It returns a winning move
using the fewest new stones, if one exists. With height fixed, it uses a
bounded number of states per column and stores back pointers to recover
the move. The minimum-size search is tested separately from the Lean
proof of the outcome.

## Why a finite check covers every length

Let $P$ be the set of words accepted by the table. It suffices to prove
that a word is in $P$ if and only if no legal move reaches $P$. On a full
board there are no moves. On every other board each move leaves fewer
empty squares, so induction gives the exact losing positions. This is
[ColumnGame.lean](lean/ColumnGame.lean), using the [same game](lean/Game.lean)
as the earlier proof.

Take consecutive columns $l,x,r$ of the **old** board. At an edge use
a missing column of zero. A possible new middle column $y$ must contain
$x$. Any added bits must lie in $l$, $r$, or in the vertical neighbors
of $x$. Write $V(x)$ for $x$ together with its vertical neighbors. The
condition for this column is

$$
x \subseteq y \subseteq l\cup V(x)\cup r.
$$

Here we view bit masks as sets of rows. At least one column must change.
The [board](lean/Board.lean), [packing](lean/Columns.lean) and
[growth](lean/Growth.lean) lemmas prove both directions of this translation.

Run the automaton on the original word and on every possible result
of a move in parallel. [Detector.lean](lean/Detector.lean) keeps three
things after a prefix.

1. The previous original column, with a special flag before the first stone.
2. The current table row on that prefix.
3. A set of pairs $(q,K)$ for alternatives that have already added a stone.
   Here $q$ is a table row and $K$ is a set of rows required in the next
   original column.

When $x$ arrives, continue each alternative whose requirement is contained
in $x$. Try each superset $y$ of $x$ and record the new row together with
$K=y\setminus(l\cup V(x))$. These bits must get their contact from
the right. Also start new alternatives from the original row, using only
strict supersets this time. Equal pairs can be merged. At the edge, an
alternative works exactly when $K$ is empty and its final bit is 1.

The required invariant is simple. At every place where the board can end,
**exactly one** of the following holds.

* The original row has final bit 1.
* Some strict alternative has no remaining requirement and final bit 1.

Starting with no alternatives gives 1,140 distinct cases. [Lean](lean/Invariant.lean)
checks the end condition and closure under all allowed next digits.
The kernel checks proof terms for the computed rows. The
[elaborator](lean/ScanReplay.lean) that discovers those rows is outside the
trusted argument. No assumption about the length of a board is used.

The independent [Python verifier](scan.py) delays each column until
its right neighbor arrives. It therefore keeps a set of rows without
requirements. This gives 4,513 cases and 49,668 transitions. It also
runs ordinary minimax over every reachable position through width four,
12,750 in total, comparing the outcome and checking the shortest replies.

## Why the number five appears

An opening word has blank columns, a digit in $\{1,2,4,8\}$, and then
more blanks. Reading five blanks at the start returns to row zero.
For each possible row just after the stone, one blank and six blanks
reach the same state. Zero and five blanks give the same final bit.
Consequently the number of blanks on either side matters only modulo
five. [OpenWord.lean](lean/OpenWord.lean) proves the implication,
and [OpeningMap.lean](lean/OpeningMap.lean) checks the cycles and the
$5\times4\times5$ remaining comparisons.

## Finding the table

The [discovery script](discover.py) builds exact trees of losing
continuations through width 14. It visits supersets of each column first.
If a move first changes the current digit, the larger digit's subtree is
therefore already known. The search drops positions with a playable
square that exposes nothing, using the [spare argument](PROOF.md#what-matters-in-a-position).

It then merges prefixes agreeing on suffixes of at most four columns.
That last step is a **guess**. The unrestricted closure check above is
what certifies the resulting automaton. The Lean proof needs only the
small text table. To reproduce the search and run the checks, use

```sh
python -B discover.py
python -B scan.py
python -B replay.py --recheck --negative
```

The first two commands use the Python standard library. The third uses
Lean 4.33.1 and includes tests requiring rejection of an illegal reply
and an incorrect final bit. See [setup and scope](README.md#check-it).

[Back to four-row LinkStones](README.md)
