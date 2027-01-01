# What a winner-preserving addition forces

A position is a sorted list of nonnegative pile sizes. In the exact seven-pile game choose two different positive piles and remove one from each. In the six-pile Moore game choose one or two. Write $x=(a,b,c,d,e,f)$ for the six smaller piles and $g\ge f$ for the seventh. Let $S$ be the sum of $x$, $T=S+f$, $L=\lfloor T/2\rfloor$. The two optimal lengths are $R(x,g)$ and $D(x)$ respectively. See the [classification](PROOF.md) for the six-pile test.

Let $(y,t)$ be a fixed nonnegative, nondecreasing list of seven additions, with $y$ denoting the first six. Assume it preserves the winner **in both directions on every sorted input**. Write $A=\sum y_i+t$.

## Conclusions

* $A$ is a multiple of four. Write $K=A/2$.
* The change in length in the exact game is independent of $g$. It equals $D(x+y)-D(x)$ and is at most $K$.
* It is exactly $K$ whenever $D(x)>L$. Our [test](PROOF.md) recognizes the complementary set in at most 21 moves. In particular the increment is always $K$ if the smallest pile starts at three or more.
* A smaller increment would require $t-y_6\ge4$. The shortfall would be even and at most $(t-y_6)/2$. A nonzero global shift must have $t>y_6$.

The [proof in Lean](lean/Consequences.lean) establishes these restrictions together with [Error](lean/Error.lean) and [Trace](lean/Trace.lean). This is a partial answer to the last question in [Sánchez Galán and Xu, §9](https://arxiv.org/pdf/2611.27343#page=17). We do not assume that any nonzero universal shift exists.

## The published reduction

[Sánchez Galán and Xu, Theorem 3.1](https://arxiv.org/pdf/2611.27343#page=3) give the following reduction. Put $N=S+g$ and $H=\lfloor N/2\rfloor$.

* For odd $N$, $R=\min(D,H)$.
* When $2D\le N$, $R=D$.
* For even $N$ with $2D>N$, $R$ is either $H$ or $H-1$.

We reproduce the needed facts from the game rules in [Clock](lean/Clock.lean), [Length](lean/Length.lean), [Reduction](lean/Reduction.lean) and [Error](lean/Error.lean). Here are the key steps. If $g>f$, every Moore move lifts to the exact game. A one-pile move takes its second counter from $g$. The two-pile moves leave $g$ alone. All exact moves project to Moore moves even at a tie.

Truncate both lengths at $h=\lfloor(N-1)/2\rfloor$, using zero for $N=0$. The truncated answers agree by induction. At an untied top, the child values agree after truncation at $h-1$. To see why this suffices, suppose one parent has length $r<h$ and the other has larger length. If $r$ is odd, match the optimal even child of length $r-1$ on the other side. The other game would then win in at most $r$ moves. If $r$ is even, every child has odd length below $r$. Matching the longer game's optimal child contradicts this bound. At a tie, $T=N$ and $D\ge H$. A move lowers the projected $T$ by at most three, so the projected children have length at least $h-1$. This also gives the truncated equality at a tie. The bound $R\le H$ is immediate from the number of counters removed.

For $2D\le N$, the sole remaining ambiguity is when $N=2D$. From even $D$, every projected child is odd and has length at most $D-1$. The same inequality holds in the next position and induction settles the outcome. From odd $D$, lift a move to an even child of length $D-1$. At a tie a single decrement leaving the maximum fixed cannot be such a move. It would leave $T'=2D-1$, impossible at even length $D-1$. Any required single decrement of a unique maximum lifts by taking from both largest piles. This fixes the parity, hence the value.

## Read the length from changes of winner

First assume $A=2K$. Every integer $h\ge L$ can be tested by choosing $g=2h+1-S$. The total is odd before and after the addition. Since the winner agrees, so do the parities of

$$
\min(D(x),h) \quad\text{and}\quad \min(D(x+y),h+K).
$$

Use $x=(0,0,0,0,2,2)$. It loses by the copying strategy, and the lower bound forces $D\ge4$. The left side at $h=3,4$ is odd then even. The right side cannot already be constant at the first sample, so it starts at $3+K$. Thus $K$ is even. For a shift of initially unknown parity, apply this argument to the doubled shift first. It shows $A$ is even. Now apply it to the shift itself to show $4\mid A$.

Fix any prefix $x$. For large $h$ the two constant values have the same parity. At $h=D(x)+1$ the first sequence has already stopped alternating, so $D(x+y)\le D(x)+K$. If $D(x)>L$, we can also sample at $D(x)-1$. This forces $D(x+y)=D(x)+K$. These are [lens, recover and shadow](lean/Trace.lean).

When $2D(x)\le N$, the same inequality holds after translation by the upper bound just proved. Both exact lengths equal their projections. Otherwise $D(x)>L$, so the projection increases by $K$ and we stay in the region $2D>N$. The odd-total answer increases by $K$. With even total the two candidates both increase by the even number $K$ and the winner chooses the same one. In all cases

$$
R(x+y,g+t)+D(x)=R(x,g)+D(x+y).
$$

## The final gap

The [preceding result](../seven-piles/PROOF.md) shows that all six entries of $y$ are even, and any nonzero global shift has $y_1>0$. Hence $t$ is even too. If the length increase ever falls short of $K$, then $D(x)=L$. Apply the lower bound to $x+y$ to see that the shortfall is at most $(t-y_6)/2$. Its parity is even, so a positive shortfall requires a gap of at least four.

Finally the losing prefix $(1,1,1,1,2,3)$ achieves $2D=T$. If $t=y_6$, the translated $T$ increases by $2K$, forcing another equality case by the upper bound. But the smallest pile would exceed one, contradicting the [classification](PROOF.md). This gives strict inequality at the top.
