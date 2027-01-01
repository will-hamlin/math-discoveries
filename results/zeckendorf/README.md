# Every longest generalized Zeckendorf game uses the same moves

[Question in §3](https://arxiv.org/pdf/2612.21935v1#page=16) · [Proof](PROOF.md) · [Sources and scope](STATUS.md) · [Lean statements](lean/Strategy.lean) · [Calculator and tests](verify.py)

Fix positive integers $c,k$. In the [generalized game](https://arxiv.org/pdf/1809.04883#page=4), a full window of $k+1$ boxes with $c$ coins apiece can be combined upwards. A box with $c+1$ coins can split. The initial boxes have special rules, included in the proof.

**For every finite starting board, all longest plays agree on the number of times each move occurs.** To realize a longest play, make any available split. Whenever no split remains, take the lowest legal combination. Repeat until the game stops. We count combining the smallest denomination as a split for this instruction.

The first split-only phase has a unique end board, the lazy decomposition for a start of $n$ units. Every longest play can be reordered through that board. The original order can miss it, even in the Fibonacci game on 15 units.

## A billion coins

For the Tribonacci game $(c,k)=(1,2)$, the lazy phase from $10^9$ units takes **1,419,643,155 moves**. Just seven more moves are needed for a longest game. The [block formula](PROOF.md#computing-the-answer) computes the length and combining vector using a linear number of arithmetic operations in the digit count.

~~~python
from verify import direct
lazy, splits, combines, length = direct(10**9, 1, 2)
assert length == 1_419_643_162
assert splits[0] == 647_798_860
assert combines == {7: 1, 13: 1, 19: 1, 29: 1}
~~~

Indices start at zero. The paper's first combination is `splits[0]`. Every other combination at paper index $i$ is `combines[i-1]`.

## Reproduce

In this directory with Python 3 and Lean 4.33.1, Std only, run

~~~sh
python -B verify.py
python -B replay.py --negative --recheck
~~~

The first command compares the strategy with all legal continuations on 59,178 game states for 20 pairs $(c,k)$, as well as 57,283 split-only states. It includes 900 starts from units, 5,120 four-box inputs and 980 further checks of the block calculation. The second command builds the proof from source, audits the axioms, replays the modules with `leanchecker` and tests rejection of a false split rule. From the repository root use `python -B verify.py --zeckendorf`.

| Lean file | Statements |
| --- | --- |
| [Moves](lean/Moves.lean) | The three boundary cases and the difference identity |
| [Splits](lean/Splits.lean) | A split can be brought to the front of a longest play |
| [Combines](lean/Combines.lean) | The least combination can go first on a stable board |
| [Termination](lean/Termination.lean) | A common decreasing weight, finite length and existence of a maximum |
| [Strategy](lean/Strategy.lean) | Optimality, multiset uniqueness, a unique split phase up to order, and factorization |
| [Audit](lean/Audit.lean) | Axiom reports and a control for the boundary rule |

The general theorems are formalized. The fast counting formulas and the 15-coin example have written arguments and executable checks.
