# The shortest Tribonacci game and all intermediate lengths

[Conjecture 3.5](https://arxiv.org/pdf/1809.04883#page=10) · [Proof](PROOF.md) · [Sources and scope](STATUS.md) · [Lean](lean/Greedy.lean) · [Calculator](verify.py)

Baird-Smith, Epstein, Flint and Miller asked whether always playing on the largest available summand attains the minimum number of turns in the Tribonacci game.

**Yes.** This works for the entire constant-coefficient $(c,k)$ family. From $n$ units the largest-input policy is deterministic. Every complete game takes exactly the minimum length plus the number of splits above the unit box. All integer lengths from the minimum to the [maximum](../zeckendorf/) occur.

For example, from a billion units the Tribonacci game can take **any integer number of turns from 647,798,864 through 1,419,643,162**. These endpoints come from the two digit calculations.

The starting condition matters. Start with the counts $(0,c+1,c,\ldots,c)$ with $k$ copies of the final $c$. The only possible lengths are **1 and $k+2$**. In particular, the Fibonacci position $2+2+3$ finishes in one or three turns, never in two.

## Reproduce

Run these commands in this directory with Python 3 and Lean 4.33.1, Std only.

~~~sh
python -B verify.py
python -B replay.py --recheck --negative
~~~

[Values.lean](lean/Values.lean) proves terminal uniqueness and invariance of the total number of combines. [Greedy.lean](lean/Greedy.lean) proves the general theorem and `conjecture_3_5`. [Interval.lean](lean/Interval.lean) proves the shortening step and the full interval theorem. The proof imports the [shared rules](../zeckendorf/lean/Moves.lean) and basic facts from the longest-game entry. [Audit.lean](lean/Audit.lean) reports dependencies. The negative test substitutes 7 for 4 as the third denomination.

The Python test enumerates all lengths, terminal boards and proper split counts on 93,588 states from 1,020 unit starts. It checks both fast counting formulas and a further 128 examples of the gap family. The gap family and the asymptotic estimate have written proofs. Use `python -B verify.py --tribonacci` at the repository root for the full replay.
