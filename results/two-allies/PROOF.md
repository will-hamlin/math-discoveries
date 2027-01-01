# Two small seats

Use the [uniform rules](../winner-thresholds/PROOF.md) with $c=1$. Write $y$ for the number of twos. A turn consumes at most two units and removes at most two twos. Only $S_1$ removes two twos. Suppose the small team could force a win.

## When two copies cannot both win

Take a shift $d$ such that no small seat is $d$ places after a small seat. Then the small team cannot force a win at the same board with two starting turns $d$ apart. Couple the two games by following the small team's strategy whenever it controls either game. It never controls both at once. The boards stay equal, so the last moves cannot both belong to the small team.

We use two consequences proved in [the team note](../team-repair/PROOF.md).

1. During $m+d$ consecutive large-team turns, if $m\ge d$, $y+m\ge2d$ and at least $2m$ units remain, the large team can choose either $S_0^m S_1^d$ or $S_0^{m-d}C_1^d$. The same board is reached $d$ turns apart. This contradicts the small team's strategy.
2. During $2d$ large-team turns, play $S_0^{2d}$. Follow any continuation consistent with the small team's strategy for the next $d$ turns. If enough units are available, $y$ must strictly increase across these $3d$ turns. Otherwise the last $d$ moves were all $S_1$, giving the long route in item 1. The short route needs only the first $2d$ opposing turns and still gives a contradiction.

All preliminary turns cost at most two units each. Whenever turns are required before a specified window, a unit move is still available. We count turns from zero.

## Separated allies

Here $d=1$ is a valid shift. If three consecutive large-team turns begin at some $s$ from 0 to 6, use $m=2$. At most $2s+4\le16$ units suffice.

Otherwise take a small seat $e$ in the first three turns, another $f$ among the next three after $e$, and another $g$ among the next three after $f$. These exist by the assumed lack of windows. Since only two small seats occur in any six consecutive turns, $g-e\ge6$. Thus $f=e+3$ and $g=e+6$. The two turns after each of $e,f$ are large-team turns. Start after $e$, use item 2 with $d=1$, then item 1 with $m=d=1$. At most $2(e+1)+6+2\le14$ units suffice.

## Consecutive allies

Use $d=2$. Let $s$ be the first nonnegative turn immediately after the pair, so $0\le s<p$. There are $p-2$ large-team turns in a row starting at $s$ and at each $s+rp$ for $r\ge0$.

* **At least eight players.** If $s\ge8$ then the opening itself has six large-team turns. Otherwise $s\le7$. Apply item 1 with $m=4$. The cost is at most $14+8=22$.
* **Seven players.** Starting at $s$, play five unit moves and allow the small team its two turns. This gains at least one two. Now use $m=3$ in the next five-turn window. At most $12+14+6=32$ units suffice.
* **Six players.** Starting at $s$, use item 2 twice. Then $y\ge2$ and the next four-turn window allows $m=2$. At most $10+24+4=38$ units suffice.

This eliminates any winning strategy for the pair. The game is finite and has just two teams, so the other team can force a win. [Pair.lean](lean/Pair.lean), [Windows.lean](lean/Windows.lean), [Runs.lean](lean/Runs.lean) and [Majority.lean](lean/Majority.lean) prove the schedule, resource and determinacy arguments for all parameter values.

## Finite reduction and sharpness

It remains to check $2\le n<38,32,22$ for $p=6,7,\ge8$, respectively.

* The first nine denominations are at least $1,2,3,5,8,13,21,34,55$. This follows by induction from the two preceding terms. Every move preserves value, so box 8 (zero-based) is unreachable here. All $k\ge8$ give identical moves in the finite range.
* For $p\ge8$ and each $k$, compute the maximum play length $L$ over starts below 22 by the recurrence zero at a terminal, otherwise one plus the maximum child length. At $p\ge L+2$ no player moves twice, and every placement of zero, one or two small seats within the first $L$ turns is realizable already with $L+2$ players. Hence only finitely many $p$ are needed.
* At a terminal the previous mover's team wins. On a small-team turn take the union of winning small-team seatings over children. On a large-team turn take the intersection. [verify.py](verify.py) implements both operations in parallel with one bit per placement. It checks 407,800 start and seating pairs, with $p$ through 39. [rotations.py](rotations.py) separately generates moves and computes large-team wins with rotations for every $p$ from 6 to 40.

The last small-team wins are at 12 for Fibonacci with six players, 7 for Fibonacci with more, 10 for Tribonacci and 11 otherwise. In the first case seats 3 and 4 suffice, in every other case seats 5 and 6 suffice (one-based). The programs check the reported cutoffs. The first program also checks these explicit witnesses. The reduction covers all untested parameter values.
