# How much gold?

There are six red counters and two blue. Your opponent adds a separate pile of gold counters. You go first. Each turn choose one action.

* Take one to four red and blue counters in total, with at most two red.
* Take any positive number of gold counters.

Whoever takes the last counter wins. **What is the only gold count that makes you lose?**

[Puzzle](puzzle.png) · [Try the grid](grid.png) · [Answer](answer.png) · [Theorem](theorem.png) · [All four cards](note.pdf) · [Post text](POST.md)

<details>
<summary>Reveal the solution</summary>

**Eight.** Label each red-blue board by the gold count that makes it a loss. Here is the entire grid needed for the puzzle.

| Blue ↓ / red → | 0 | 1 | 2 | 3 | 4 | 5 | 6 |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 2 | 2 | 3 | 4 | 5 | 6 | 7 | **8** |
| 1 | 1 | 2 | 3 | 4 | 5 | 3 | 4 |
| 0 | 0 | 1 | 2 | 0 | 1 | 2 | 0 |

From each cell use the smallest nonnegative number missing among its color moves. You can go up to two columns left, up to two rows down, or both. Use the bottom left as your first cell. In the top right corner, the eight destinations carry all the numbers 0 through 7.

When your gold count equals your label, every move breaks equality. With too much gold you can take the excess. With too little you can move to the label equal to the gold count. This proves the rule by induction starting at the empty board.

</details>

## What happens on a bigger board?

**Nine gold always gives the first player a win**, for any number of reds and blues. Every number from zero through eight is the losing count for some mix. Exactly the boards with $6+2q+3j$ red and $2+3q$ blue have losing count eight, for nonnegative integers $q,j$.

Adding two red and three blue keeps the same losing gold count. With [the 2,027 counters](../nested-colors/) the only losing gold count is seven. This is a stronger symmetry than preserving the winner with no gold, and the [three-color example](../nested-colors/PROOF.md#a-separate-pile-can-break-the-symmetry) shows where that distinction matters.

The [formula and proof](PROOF.md) give the exact Sprague-Grundy function, a winning move and the sharp largest value for **every positive red limit and every total limit at least that large**. See the [search notes](STATUS.md) for scope.

## Check it

From this directory run

```sh
python -B verify.py
python -B replay.py --recheck --negative
```

The [Python checker](verify.py) computes 101,695 values from the moves and checks 657,020 winning moves. It independently plays out 64,736 positions with a gold pile. The [Lean proof](lean/GoldAudit.lean) uses Lean 4.33.1 and Std. The replay checks source digests, builds in a temporary directory, runs leanchecker, audits axioms and checks that changing seven to eight fails.

Will Hamlin with OpenAI Codex · 31 December 2026
