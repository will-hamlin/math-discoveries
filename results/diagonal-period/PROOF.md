# No uniform start, even on parallel lines

**Question.** Can eventual periodicity on each rational line hold without strong eventual periodicity? Yes. Thus the answer to [Problem 58 of Larsson, Saha and Yokoo, preprint v4](https://arxiv.org/pdf/2307.12458v4#page=30) is **no**.

We consider nonnegative integer positions $(x,y)$. The player to move chooses a vector in a fixed finite set, subtracts it without making a coordinate negative and loses if no move is possible. Call a position L if the player to move loses with perfect play, and W otherwise.

## The short proof

Use the one allowed move $(1,2)$. The game lasts exactly

$$H(x,y)=\min(x,\lfloor y/2\rfloor)$$

turns, so L means that $H$ is even. Along a line $y=px/q+c$ of positive rational slope, the sign of $y-2x$ eventually stabilizes. A displacement of $(4q,4p)$ stays on the line and increases the controlling term by an even integer. Thus every such line is eventually periodic.

Now take $y=x+m$ for any positive even integer $m$. Before $x=m$ the outcomes alternate. From $m$ onward they read LLWW on repeat. Hence any eventual period must be a multiple of four, since it must map consecutive losses to consecutive losses far out in the sequence.

At $x=m-2$ the result is L. Every positive multiple of four steps later it is W. The preceding alternating part can therefore contribute at most its final letter. It contributes exactly that letter, since $x=m-1$ is a win, matching the backward extension of LLWW. The first possible start is $m-1$. Let $m$ grow. This proves that no uniform starting bound exists, even for a single slope and with no restriction on the size of the period. $\square$

### Reading Definition 56

The paper's variables $T$ and $x'$ measure the horizontal displacement and starting coordinate. Lines with lattice points have infinitely many in the first quadrant. If one bounds $T$ itself uniformly over slopes, the line $y=x/q$ already forces $q\mid T$, independently of the game. The proof above avoids this issue. On the parallel diagonals it makes no difference whether one counts horizontal units or successive lattice points, and all shortest eventual periods are four. The start alone is unbounded. We use a bound independent of all three line parameters, as in the strong version of Definition 56.

## A family with choices

Fix $k\ge1$, put $d=k+1$ and include every $(j,2j)$ for $1\le j\le k$. Optionally add **any** other moves from $[1,k]\times[2,2k]$. For example, take $(1,2),(1,3),(2,4)$. This gives genuine choices with nonparallel moves.

**Claim.** A board loses exactly when $d\mid H$. Each move drops both terms in the minimum by at least one and at most $k$, so the same holds for $H$. Conversely each drop $j$ from 1 to $\min(k,H)$ is realized by $(j,2j)$. No two multiples of $d$ are connected. From a nonmultiple, remove the remainder with the corresponding move to reach a multiple. Induction on $H$ proves the claim.

**Every rational line.** Clear denominators to write its equation as $qy+a=px+b$, with $p,q>0$ and $a,b\ge0$ integers. If $p<2q$ and $x\ge a+b$, then $y\le2x$. If $p>2q$ and $x\ge a+b$, then $y\ge2x$. If $p=2q$, the difference stays fixed. A step $(2dq,2dp)$ increases $H$ by either $2dq$ or $dp$ throughout this range. Both preserve the outcome. This also covers negative intercepts, at all nonnegative lattice points under consideration.

## Exact start on every diagonal with extra blues

For $m\ge0$, set $r=m\bmod d$ and $t=m-r$. On $y=x+m$, the starting index $N$ and period $T$ work **if and only if** $T$ is a positive multiple of $2d$ and $N$ is at least

$$
\begin{cases}
\max(0,m-k) & r=0, \\
m-1 & r=1, \\
t+1 & 2\le r<d.
\end{cases}
$$

Indeed, past the crossing $x=m$, the height is $\lfloor(x+m)/2\rfloor$. The losses come in pairs with their first elements exactly $2d$ apart. Every possible eventual period is therefore a multiple of $2d$. For any such period the tail, extended backwards, predicts L precisely when $d\mid\lfloor(x+m)/2\rfloor$. An index disagreeing with this prediction cannot belong to a periodic suffix, since enough iterations would reach the tail. Conversely, an interval continuing forever and agreeing everywhere with this prediction is periodic.

For $x<m$ the actual losing test is $d\mid x$. We only need the last mismatch.

* If $r=0$, the indices strictly between $m-d$ and $m$ satisfy neither test. At $m-d$, when nonnegative, only the actual test holds.
* If $r=1$, both tests hold at $t=m-1$. At $t-1$, when nonnegative, only the prediction holds.
* If $r\ge2$, neither test holds strictly between $t$ and $m$. At $t$, the actual result is L but the predicted height is $t+\lfloor r/2\rfloor$, strictly between consecutive multiples.

This proves both directions, including small offsets with no mismatch. In particular, $k=1$ gives the same start $\max(0,m-1)$ for both parities of $m$.

## Formal correspondence

* [Game.lean](lean/Game.lean) defines the recursive losing predicate directly on legal moves. The theorem `result` proves the height test.
* [Periodicity.lean](lean/Periodicity.lean) expresses lines using cleared denominators. A shift $(T,L)$ must satisfy $qL=pT$. This is equivalent to the paper's lattice requirement on nonempty lines. Empty lines impose no restriction on eventual periodicity, and the uniform-start counterexample uses only populated lines. The separate theorem `denominator` handles literal horizontal periods.
* [Late.lean](lean/Late.lean) proves `problem58`, `three_moves` and `million`. In particular `no_start` rules out a common starting bound even with unrestricted periods.
* [Every.lean](lean/Every.lean) proves `all_diagonals` for every nonnegative intercept and the one-move formula `every_offset`. Subtraction on natural numbers truncates at zero.
* [Audit.lean](lean/Audit.lean) lists the statements checked. [Replay instructions](README.md#check-it) include the deliberate change from 999,999 to 999,998.
