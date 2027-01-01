# A team wins at the printed cutoff

[Theorem 1.9 of Miller, Sosis and Ye](https://www.fq.math.ca/Papers1/60-5/miller1.pdf#page=13) asserts that no team can force the last move once $n\ge2d^2+4d$, with $t\ge c+2$ teams of $d=t-c$ consecutive players each.

**Take 16 units, six teams of two and $c=4$.** The cutoff is exactly 16. Every move is forced.

$$
 (16,0)\longrightarrow(11,1)\longrightarrow(6,2)\longrightarrow(1,3).
$$

The coordinates count ones and fives. Three fives are too few to combine or split. The third player makes the last move, so **Team 2 wins**. This works for every $k\ge1$.

There are also counterexamples with choices. With four teams of two, $c=2$ and $k\ge2$, Team 3 can force the last move on turn 5 or 6, again at 16 units. And for each fixed team size the failures extend to arbitrarily large numbers of units as $c$ grows.

[Proof and strategy](PROOF.md) · [Sources and scope](STATUS.md) · [Lean family](lean/Examples.lean) · [Lean strategy](lean/Choices.lean)

```sh
python -B results/team-bound/verify.py
python -B results/team-bound/replay.py --negative --recheck
```

Python enumerates all opposing replies and checks 560 further instances. Lean 4.33.1 checks both examples and the unbounded family directly against the move rules, with a separate kernel replay and a false cutoff as negative control.
