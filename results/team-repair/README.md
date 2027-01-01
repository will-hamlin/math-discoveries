# A corrected bound for teams of consecutive players

The [16-unit games](../team-bound/) show that a cutoff depending only on team size cannot hold across uniform Zeckendorf games. Here is a sufficient replacement. It also allows the size of a team to vary independently of the number of teams.

Put $b=c+1$. Let $t\ge c+2$ teams have $d\ge1$ consecutive seats each, with Team 1 moving first for $d$ turns. No team can force the last move if

$$
n\ \ge\ \begin{cases}
db((d+2)b+d) & t=c+2,\\
db(2b+1) & t\ge c+3.
\end{cases}
$$

This holds even if additional tokens are present alongside the $n$ units.

In [Miller, Sosis and Ye's Theorem 1.9](https://www.fq.math.ca/Papers1/60-5/miller1.pdf#page=13), $d=t-c$. The bound then simplifies to **$4b(2b+1)$ for $d=2$** and **$db(2b+1)$ for $d\ge3$**. These are sufficient bounds. Minimality is open here.

The key is a pair of plays ending at the same board exactly one team apart. When opponents have too few turns to execute both plays, any strategy that could win has to leave more tokens in the second box on each circuit. After at most $d$ circuits, both plays fit.

[Proof](PROOF.md) · [Sources and scope](STATUS.md) · [Lean theorem](lean/Corrected.lean)

```sh
python -B results/team-repair/verify.py
python -B results/team-repair/replay.py --negative --recheck
```

The tests compare 1,056 pairs of plays and exhaust 48 starts at and above the bounds. Lean 4.33.1 checks the strategy argument, with a separate kernel replay and negative control.
