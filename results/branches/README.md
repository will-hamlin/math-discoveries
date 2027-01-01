# One coin can escape the main branch

[Open question, §3](https://arxiv.org/pdf/2612.21935v1#page=16) · [Game rules](https://arxiv.org/pdf/2612.21319v1#page=5) · [Proof](PROOF.md) · [Sources](STATUS.md) · [Lean](lean/BranchCounts.lean)

In the $m$-branch Zeckendorf game, pairs of units in a shared box can be sent down any branch. Subsequent moves must stay on a single branch, with returns to the shared box allowed.

**Every longest play takes place entirely on one branch, with at most one exception.** A single pair of units may go to a second branch, where it stays as a 2. For $m\ge2$ this is possible exactly when the ordinary lazy expansion begins

$$
\underbrace{0}_{1},\
\underbrace{1}_{2},\
\underbrace{0}_{3},\
\underbrace{1}_{5}
$$

in increasing denomination order. The first examples are $7,15,20,28,36,41,49,54,57$.

Thus every longest play has the ordinary maximum length and the same aggregate move counts. Every such play can be reordered through the ordinary lazy expansion **keeping all its branch labels**. Counting labels separately gives $m$ possible move multisets for $n\ge2$ outside the exceptional case, and $m^2$ in the exceptional case. For $n=0,1$ the sole play is empty.

## Seven coins

Use the source's one-based notation. On branch A, play

$$
C_1,\ C_1,\ C_1,\ S_2,\ C_1,\ S_2,\ S_3.
$$

This leaves a 5 on A and two units in the shared box. The final $C_1$ can place the 2 on A or on B. Both games take eight turns, the maximum. Even renaming branches cannot turn one occupied branch into two.

## Check

In this directory, run

~~~sh
python -B verify.py
python -B replay.py --negative --recheck
~~~

The Python program explores every legal move and retains all tied optimal multisets. It checks 87 starting pairs through 28 units on two branches, 22 on three, 18 on four and 15 on five, with 195,629 states across the four runs including one-branch baselines.

The Lean 4.33.1 proof uses Std and [the ordinary-game formalization](../zeckendorf/lean/Strategy.lean). [BranchGame](lean/BranchGame.lean) handles projection, optimality and the label-preserving reordering. [BranchColors](lean/BranchColors.lean) handles adjacent coins, the root, and the restriction to one main branch. [BranchCounts](lean/BranchCounts.lean) proves necessity, construction, the exact criterion and the seven-coin example. [Audit](lean/Audit.lean) lists the checked statements. The numerical count of distinct multisets follows in the written proof. From the repository root run `python -B verify.py --branches`.
