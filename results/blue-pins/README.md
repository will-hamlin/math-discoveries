# Blue Pins

[Illustrated note](note.pdf) · [Proof](PROOF.md) · [Solver](blue.py) · [Scope and prior work](STATUS.md)

One row of 120,000 pins. In each block of 120, pins 1, 7, 9, 31 and
37 are blue. All the others are gray.

Take a blue pin alone or with its immediate right neighbor. Paint
everything to its right in that piece blue. Stop at any existing gap.
Gaps stay open. Play in any piece. Whoever takes the last pin wins.

**Of the 10,000 legal openings, just one wins. Which one?**

![The rules of Blue Pins with the first forty pins shown, five of them blue.](puzzle.png)

<details>
<summary>Show the winning move</summary>

**Take pins 31 and 32.** The two pieces have lengths 30 and 119,968,
but each has [game value one](values.png). Any move breaks the tie.
Play in the side with higher value to make the two values equal again.
Keep doing this and you get the last move.

![Removing the fourth blue pin with its gray neighbor leaves two sides of equal value.](answer.png)

[Why the move is unique](choices.png) · [Proof with five starting values](PROOF.md#2-five-numbers-suffice-for-whole-blocks)

</details>

## A whole row acts like a pile

The same opening wins uniquely for **every positive multiple of 120**.
For several rows, treat each group of 120 pins as one stone in Nim.
The winner and every winning opening follow directly.

* With rows of 120 and 240, take pins 151 and 152 of the longer one.
* Add a third row of 360 and **every** opening loses.
* To reduce a pile of $m$ blocks to $q<m$ in Nim, take pins
  $120q+31,120q+32$ of that row. This is the only opening that leaves
  exactly the required value. The rule describes the opening.
  Pieces left in later play can have other lengths.

[Three rows illustrated](nim.png) · [Formal opening rule](lean/Together.lean)

## A counterexample about repeating rules

From 68 on, the player to move loses exactly when the length is 1
modulo 6. But a row of $120m$ pins has value $8m$, so the full
sequence is unbounded. [The winner](winner.png) can have a short
period even while the values grow.

We also give a variant in which **all cuts are legal** and the left
piece keeps a mark. At five length residues the player can exchange
the marked row for any Nim pile smaller than 16. The right piece
always plays ordinary Kayles. Every positive starting length wins.
The value at $83+120m$ is $16+8m$. Thus even bounded periodic extra
choices do not force the full value to repeat.

These are counterexamples to two stronger guesses we formulated while
working on [Star Kayles](../star-kayles/README.md). The [second
counterexample](lean/Traded.lean) points out why the fixed graph in
[Beideman, Bowen and Müyesser's Conjecture 2](https://math.colgate.edu/~integers/ug4/ug4.pdf#page=21)
matters. The conjecture for actual stars remains unresolved here.

## Play and verify

Use Python 3.10 or newer. All scripts use the standard library.

```sh
python -B blue.py 120000
python -B blue.py 120 240 360
python -B blue.py 30 --plain 119968
python -B blue.py --marked 323 --heap 32
python -B verify.py
python -B verify.py --full
python -B replay.py --recheck --negative
```

Give the [solver](blue.py) initially colored lengths first. Use
`--plain` for all-blue fragments, `--marked` for the exchange
variant and `--heap` for ordinary Nim piles. The output numbers pins
from one **in the current piece**. A move family with parameter $k$
lists every starting pin in that arithmetic progression.

The solver checks at most two blocks for a target value in a colored
row. All possible values from block pair $c$ lie between $16c$ and
$16c+15$. For ordinary fragments, a split with both sides at least 71
has values determined by the cut residue modulo 12. In a marked row
use 120 to track the exchange residues as well.

[The verifier](verify.py) computes the three mex recurrences directly,
independently numbers legal moves on the puzzle board, reads the
table in [Colors.lean](lean/Colors.lean) and plays on labeled pins
without using XOR. The full run checks the recurrences through 2,400,
132,366 labeled states and 1,650,432 moves. For the 120,000-pin puzzle
it uses the proved block and path formulas to evaluate all 10,000
moves.

[The replay](replay.py) needs Lean 4.33.1 with Std. It builds from
source in a temporary directory, including nine shared modules from
[Star Kayles](../star-kayles/lean/Play.lean). Keep those directories
side by side. The [audit](lean/Audit.lean) checks 23 statements.
The negative test changes the value at two pins and requires rejection.
The formal game encodes each cut by the two lengths and the width.
The identification of those lengths with the physical coloring rule
is in [Section 1](PROOF.md#1-what-a-move-leaves-behind).
