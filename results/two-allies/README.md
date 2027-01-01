# Two allies against everyone else

Fix $p\ge6$. Seat two allies anywhere in the cycle. The other $p-2$ players form the larger team. At what point can the larger team always force the last move, regardless of seating?

For the $(1,k)$-nacci game the [published bound](https://www.fq.math.ca/Papers1/60-5/miller1.pdf#page=15) is 36 units. The **least** bounds are

| Game | 6 players | 7 or more players |
|---|---:|---:|
| Fibonacci, $k=1$ | 13 | 8 |
| Tribonacci, $k=2$ | 11 | 11 |
| $k\ge3$ | 12 | 12 |

For example, with six players and 12 ones in the Fibonacci game, Players 3 and 4 can defeat the other four. At 13 ones, every pair loses to the other four. The same holds at all larger starts.

For exactly five players, see [three against two](../five-players/) for the first three recurrence lengths.

**Verification split.** [Lean](lean/Majority.lean) proves the larger team wins from 38 units when $p=6$, 32 when $p=7$ and 22 for $p\ge8$. A finite reduction and [exhaustive check](verify.py) settle all remaining inputs and prove sharpness. A [second implementation](rotations.py) independently computes the larger team's outcomes using relative seats.

[Proof](PROOF.md) · [Sources and scope](STATUS.md)

```sh
python -B results/two-allies/verify.py
python -B results/two-allies/rotations.py
python -B results/two-allies/replay.py --negative --recheck
```
