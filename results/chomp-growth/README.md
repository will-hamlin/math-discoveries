# Which row wins?

The only winning first bite on a three-row chocolate bar of width 8 is in the middle row. Add one column and the winning bite moves to the bottom. How often does each row win as the bar gets wider?

[Try the puzzle](puzzle.png) · [Illustrated note](note.pdf) · [Proof](PROOF.md) · [Lean](lean/Audit.lean) · [Prior work](STATUS.md)

<img src="answer.png" alt="At width 8, bite square 5 of the second row. At width 9, bite square 7 of the third. A key identifies the winning row at each of the first 20 widths." width="480">

Eating the upper left square loses. A bite takes the square and everything to its right in that row, then makes the same cut in the rows below. [Erez Sheiner proved in 2026](https://arxiv.org/abs/2605.23837v2) that exactly one first bite wins on every three-row rectangle.

## Two growth bounds

Keep both shorter rows at length $q$. There is just one top length $D(q)$ that makes the position lose for the player to move. For example, $D(4)=8$. Let $A(q)$ count how many widths from 1 through $q$ have a winning bottom-row opening.

For any fixed extra amount $M\ge0$, **each of these two inequalities holds on a set of indices of positive lower density**.

$$
D(q)>1.621q+M,\qquad A(q)>0.382q+M.
$$

For each inequality there is a fixed positive fraction of successes in every sufficiently long initial segment. The two sets of indices may differ. The proof gives a very small guaranteed fraction, at least $2^{-300000}$ in the limit inferior. Weighting index $q$ by $1/q$ gives much larger guarantees, respectively $1/62535$ and $1/2950$ of the total weight in the limit inferior.

The [2005 paper](https://research.tue.nl/files/1993931/624288.pdf#page=9) suggests that $D(q)/q$ tends to about 1.7071 and the bottom-row proportion tends to about 41.42%. **Both limits remain open here.** The theorem rules out smaller candidate limits. In particular the diagonal ratio cannot converge to the golden ratio, about 1.6180.

## A small check

| $q$ | $D(q)$ | $A(q)$ | Cutoffs $1\le t\le q$ with $A(t)>0.382t$ |
| ---: | ---: | ---: | ---: |
| 10 | 18 | 4 | 5 |
| 50 | 87 | 21 | 42 |
| 100 | 171 | 41 | 92 |
| 500 | 855 | 207 | 492 |
| 1,000 | 1,708 | 414 | 992 |

In this sample all 1,000 positive indices satisfy $D(t)>1.621t$. The proof does not extrapolate the sample.

## Why the proof works

When the same top length appears in two losing boards, it can link two columns of the Chomp table. The rules prevent two links on the same row from sharing a starting point or sharing an endpoint. Long links cost more when early columns carry more weight. Counting the links one way sets a minimum total cost. Counting the unused endpoints on rows that eventually become constant sets a maximum. For the two thresholds, those estimates are incompatible unless enough large values occur.

[Read the argument](PROOF.md) or go directly to the [two finite frequency inequalities](lean/Hits.lean) and the [theorems about game boards](lean/Main.lean).

## Reproduce

From the repository root with Python 3.10 or later, run

```sh
python -B results/chomp-growth/verify.py
```

This compares all 39,710 boards through width 60 against direct play, computes the two sequences through 1,000 and checks the weighted estimates with exact fractions at three cutoffs and four shifts.

The formal proof uses Lean and mathlib 4.33.1. With [Elan](https://github.com/leanprover/elan) installed, run

```sh
cd formal
lake exe cache get
cd ..
python -B results/chomp-growth/replay.py --recheck --negative
```

Alternatively pass `--packages` pointing to the directory of matching compiled dependencies. The [toolchain](../../formal/lean-toolchain) and [manifest](../../formal/lake-manifest.json) fix the versions. The replay works in a temporary directory. It checks source hashes, compiles all 18 local modules, checks the listed theorems for unexpected axioms, invokes Lean's kernel replay on the local modules, and verifies that the proof at 1.621 cannot simply be reused as a proof at 1.622. The last test says nothing about the truth of the stronger inequality.

[Scope and credit](STATUS.md) · [Four-row Chomp](../chomp/) · [Catalogue](../../CONTENTS.md)
