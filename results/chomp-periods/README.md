# When does three-row Chomp start repeating?

Take a chocolate bar with three left-aligned rows of lengths $p\ge q\ge r$. A bite takes its square, everything to the right in that row and the corresponding part of every row below. Taking the upper-left square loses.

Fix the bottom length $r$. How much longer than the middle row should the top row be to leave the other player a losing position?

With **120 squares in the bottom row**, from a middle length of 170 onward, the answer is **72 more for an even length, 70 more for an odd length**. At 169 the answer is only three more. With **402 squares** on the bottom, starting at 571 the answers go **236, 237, 237, 234** and repeat. These are known examples. We give a general bound for how long to wait and how long the pattern can be.

## The result

Some rows run out of losing positions. For the rest, the extra length eventually repeats. Write $n$ for the number of bottom lengths under consideration, starting at zero. Write $g(i)$ for the largest possible order of a permutation of $i$ objects. Equivalently, split $i$ into positive parts and maximize their least common multiple.

**There is one period $P$ for all the surviving rows $0,\ldots,n-1$ with**

$$
1\le P\le B_n=\prod_{i=1}^n g(i)\le n^{n\lfloor\sqrt{2n}\rfloor}.
$$

**Every eventual common period $P>0$ works from column $2n+n^6P$ onward.** In particular this holds for the actual least common period. For each row that runs out, its last losing position has $q\le 2r$.

The key step is to follow pairs of slots in a moving set of previous answers. Once the updates act by a fixed permutation for long enough, a pair of slots must return together. This makes it possible to prove that the permutation keeps working. Inspecting all subsets of slots would give a much larger estimate.

For $r=120$ the earlier closed-form onset estimate $4\prod_{k=1}^r\binom{k}{\lfloor k/2\rfloor}$ has 6,890 binary digits. The new $2n+n^6 B_n$ has 2,334. Both vastly overestimate the actual onset of 170. Even the smaller estimate using the known $P=2$ has a long way to go. The improvement is asymptotic and does not require observed period data.

[Proof](PROOF.md) · [Prior results and comparisons](STATUS.md) · [Lean theorem](lean/Cascade.lean) · [Order and growth of the starts](STARTS.md) · [Experiments](experiment/)

## A related question from 2005

A start is a losing board of the form $(p,p,s)$. As the width $p$ increases, must $s$ always increase? [A deletion rule](STARTS.md) recovers each new row from entries of earlier frozen rows. It gives an exact test for a reversal, a formula for the largest row seen so far, and an equivalent formulation of the growth question. The 2005 ordering and growth conjectures remain open here.

## Verification

```sh
python -B results/chomp-periods/verify.py
python -B results/chomp-periods/replay.py --recheck --negative
```

The first command needs only Python. It checks all 20,824 boards through width 48 by direct play, certifies both examples by returning the entire state to its initial value and recomputes the numerical comparisons. The second uses Lean and mathlib 4.33.1 with the cache from [formal](../../formal/). It checks 24 modules, including the game rules from [the growth result](../chomp-growth/lean/Game.lean) and the permutation lemma from [the eight-card result](../eight/PROOF.md). It also replays the declarations with `leanchecker`, checks the [axiom reports](lean/Audit.lean) and requires Lean to reject changes to both the exponent and the row index.

The general period theorem, the ordering criteria and the finite bounds transferring errors between the two sequences are formalized. The asymptotic comparisons, numerical examples and experimental observations are outside the Lean claim.
