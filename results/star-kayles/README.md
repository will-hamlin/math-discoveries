# The missing 58

[Illustrated note](note.pdf) · [Proof](PROOF.md) · [Solver](kayles.py) · [Prior work](STATUS.md)

Take turns cutting one or more edges that meet at a single dot. All
remaining pieces stay in play. Whoever cuts the last edge wins.

Fix six short spokes at the center and vary the length of one long
tail. The **second player** wins at 34 and 46, then again at 70, 82,
94, 106 and every twelfth length after that. What happened at 58?

![A six-spoke star with one 58-edge tail. The second player wins at lengths 34, 46, 70, 82 and 94. Who wins at 58?](puzzle.png)

<details>
<summary>Show the winning cut</summary>

**Go first. Cut the first edge of the tail and any two spokes.**
Exactly 15 of the 241 legal moves win, one for each pair of spokes.

The four-spoke star and the detached 57-edge path have the same
game value, four. Every move changes the value of one piece. Move
in the piece with the higher value to restore equality. You will
get the last move.

![Crosses mark two short spokes and the first edge of the path. Four surviving spokes and the 57-edge path both have game value four.](answer.png)

[The equal-value strategy](values.png) · [Formal check](lean/FiftyEight.lean)

</details>

## The losing positions

Count the short spokes separately from the tail. For positive tail
lengths the first player loses **exactly** in the following cases.

| Short spokes | Losing tail lengths |
| ---: | --- |
| 0 or 1 | None |
| 2 | 7, 10, 19, 31 |
| 3 | 6, 18, 22, 30 |
| 4 | 12, 16, 24, 29, 36 |
| 5 | 23, 28, 35 |
| 6 | 34, 43, 46 and $70+12t$ for all integers $t\ge0$ |
| 7 or more | None |

Without a tail the first player takes all the spokes. The empty board
loses. For any fixed tail length, at most one spoke count can lose.

**Only six spokes give infinitely many losses.** From tail length
59 onward, a game loses exactly when there are six spokes and the
length has remainder 10 on division by 12. No earlier cutoff works,
even if we permit a longer period. [The complete list](losing.png)
fits on one page.

## What this resolves

Beideman, Bowen and Müyesser [asked in 2020](https://math.colgate.edu/~integers/ug4/ug4.pdf#page=21)
whether the **full game value** eventually repeats for each star,
with a period divisible by 12. A value, or nimber, is the smallest
nonnegative integer missing from the values one can reach in a
single move. Zero means the player to move loses.

* **Every winner.** [Lean checks](lean/Audit.lean) the entire outcome
  classification, the gap at 58 and the minimum period and exact
  onset of the full values for zero through seven short spokes.
* **Every fixed value.** Fix a spoke count and any one number. The
  lengths where the game has that number are eventually periodic.
  In fact this holds for a growing path attached to any fixed finite
  graph. [The proof](PROOF.md#5-a-fixed-graph-with-one-growing-path)
  derives the recurrence from the edge rule. [Lean](lean/Fixed.lean)
  checks the general recurrence theorem and its [application to
  stars](lean/Consequences.lean).
* **Full values through 4,096 spokes.** The [computer-assisted
  certificates](periods.txt) apply to every tail length for each size
  in that range. The first 76 rows, counting zero, have least period
  12. At 76 spokes the period becomes **48**. At 77 it is 12 again.
  The longest period in the table is 23,040, first at 3,116 spokes.
  The proofs for rows beyond seven use separate computations.

![Four groups of twelve values at 76 spokes, starting at lengths 498, 510, 522 and 534. The value 110 occurs only once in the 48-entry period.](period.png)

**Conjecture 2 remains unresolved here for arbitrary spoke counts.**
A different period may work for each fixed value. A bound on the
values at each fixed star size would suffice for a common period.
All listed least periods are multiples of 12. The example at 76
refutes the stronger guess that 12 always suffices.

For Question 6 there is a convention issue. Counting the center
as a vertex of the original star makes parameter two an ordinary
path. Counting arms as suggested by Figure 4 gives a path with one
extra edge at this parameter. Either path inherits periodicity
immediately. With two **short** spokes, the first branching case, we
prove the least period is 12 starting at length 152. That calculation
uses a finite check of our asymmetric recurrence. See [the source
discussion](STATUS.md) for earlier observations and other readings.

## Play and check

From this directory, use Python 3.10 or newer, with the standard library.

```sh
python -B kayles.py 6 58
python -B kayles.py 6 70
python -B kayles.py 1000 123456789
python -B verify.py
python -B verify.py --full
```

[kayles.py](kayles.py) takes the spoke count first and the tail length
second. It gives a winning move whenever one exists. Through seven
spokes it also counts every winning move without iterating through
the length of a long tail. [verify.py](verify.py) recomputes the
first change of period from the literal mex rule, checks the packed
Lean input and separately solves labeled graphs. The larger run covers
91 boards, 98,305 positions and 3,409,827 moves through 12 edges.

```sh
python -B replay.py --logic --recheck --negative
python -B replay.py --recheck --negative
```

[replay.py](replay.py) builds with Lean 4.33.1 and Std in a fresh
directory. The shorter run leaves correctness of the eight packed
rows as a hypothesis for the star results. The full run checks those
rows, audits the combined statements and replays them with
`leanchecker`. The negative test reverses the value of the one-edge
path and requires rejection by the kernel.

For the longer table, use an optimizing C++20 compiler. The two programs
implement the recurrence in different orders. They can take several
minutes. [The proof guide](PROOF.md#6-the-larger-finite-certificates)
explains the cutoffs and minimality checks.

```sh
c++ -O3 -std=c++20 bands.cpp -o bands
./bands 4096 420000 23040 > generated.txt
diff -w periods.txt generated.txt
c++ -O3 -std=c++20 cross.cpp -o cross
./cross periods.txt
```

For a quick example, `./bands 76 667 48` verifies the first change
of period. Each line lists the spoke count, least period, earliest
onset, minimum and maximum over all lengths including zero.
