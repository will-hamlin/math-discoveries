# Who wins every uniform Zeckendorf game?

Miller, Sosis and Ye proved that for $n\ge (c+1)^3+c+1$, Player 1 wins for even $c$ and Player 2 for odd $c$. Their [§5](https://www.fq.math.ca/Papers1/60-5/miller1.pdf#page=17) asks for the best threshold and the missing small starts.

Write $b=c+1$. The **least** starting point for that rule is

| Recurrence parameter | Threshold | Example for $c=2$ |
|---|---:|---:|
| $k=1$ | $b^3-3b+1$ | 19 |
| $k=2$ | $b^3-1$ | 26 |
| $k\ge3$ | $b^3$ | 27 |

The rule fails exactly one step before each threshold. This recovers 3 for Fibonacci and gives 7 for Tribonacci.

**All smaller starts.** Let $D$ be the third denomination, $b^2-1$ for $k=1$ and $b^2$ otherwise. Write $n=qD+tb+u$ by successive division, first by $D$, then by $b$. Player 1 wins exactly when $qb+t$ is odd. As usual the player to move loses if there is no move.

See the [proof](PROOF.md), [sources and scope](STATUS.md) and [winner calculator](verify.py). The [Lean theorem](lean/Sharp.lean) checks both players and the optimal threshold for all positive $c,k$ and nonnegative $n$. This classifies the winner from units. It leaves the question of an efficient move policy on arbitrary boards open.

```sh
python -B results/winner-thresholds/verify.py
python -B results/winner-thresholds/replay.py --negative --recheck
```

The first command compares against exhaustive normal play at 4,350 starts. The second uses Lean 4.33.1 with the shared [moves and termination modules](../zeckendorf/lean/Termination.lean), runs the kernel replay and requires rejection of a wrong threshold.
