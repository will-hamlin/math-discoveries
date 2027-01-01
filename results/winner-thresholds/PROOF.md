# The first four denominations suffice

Index the boxes from zero. For $c,k\ge1$ take $w_0=1$ and

$$
 w_{i+1}=c\sum_{j=\max(0,i-k)}^i w_j+\mathbf1_{i<k}.
$$

A combine $C_i$ consumes the displayed inputs (the extra 1 is a unit) and produces one $w_{i+1}$. A split $S_i$ consumes $b=c+1$ copies of $w_i$ and produces one $w_{i+1}$, plus one unit if $i=k$ or $c$ copies of $w_{i-k-1}$ if $i>k$. The move $C_0$ coincides with $S_0$. The player making the last move wins. The [termination proof](../zeckendorf/lean/Termination.lean) ensures that every board here has a well-defined outcome.

Put $\alpha=c$ for $k=1$ and $b$ otherwise. Put $\beta=0,c,b$ for $k=1,2,\ge3$ respectively. The first four denominations are

$$
1,\quad b,\quad D=cb+\alpha,\quad F=cD+cb+\beta.
$$

Write $(x,y,z,t)$ for the counts in those boxes, with all others zero. The opening uses just these changes.

| Move | Change |
|---|---|
| $S_0$ | $(-b,1,0,0)$ |
| $C_1$ | $(-\alpha,-c,1,0)$ |
| $S_1$ | $(b-\alpha,-b,1,0)$ |
| $C_2$ | $(-\beta,-c,-c,1)$ |
| $S_2$ | $(\alpha-\beta,0,-b,1)$ |

The input requirements still apply. In particular $S_1$ needs $b$ copies in box 1. [Rows.lean](lean/Rows.lean) derives the changes and bounds all possible moves, including at the short recurrences.

## Why one choice can be ignored

At $X=(x,c,z,0)$ with $z<c$ and $x\ge\alpha$ the direct move $C_1$ gives $Z=(x-\alpha,0,z+1,0)$. The only alternative is $S_0$, when affordable. **That alternative always gives the opponent a win.**

* If $Z$ loses for its mover, the opponent can play $S_1$ to reach $Z$.
* If $Z$ wins, its only possible move is $S_0$ since $z+1\le c$. Its child must lose. The opponent reaches that same child by $C_1$ after our $S_0$. The units suffice because $x-\alpha\ge b$.

Consequently $X$ has the opposite outcome from $Z$. Starting from $(m+D,0,z,0)$, the first $c$ moves are forced $S_0$ moves, then this calculation applies. So exchanging $D$ units for one token in box 2 changes the outcome exactly as $b$ forced moves would. See [Transfer.lean](lean/Transfer.lean) and [Blocks.lean](lean/Blocks.lean).

## Below the fourth denomination

For $n<F\le bD$ let $q=\lfloor n/D\rfloor$ and $t=\lfloor(n-qD)/b\rfloor$. We can apply the exchange $q\le c$ times. The remaining $t\le c$ moves $S_0$ are forced. There is no $C_1$ since the remainder was less than $D$, and no $C_2$ since $n<F$. No split remains. Backing up from this loss, the first player wins precisely when $qb+t$ is odd.

## At or above the fourth denomination

After $c$ exchanges and $c$ more forced moves $S_0$, the outcome depends on the board

$$
 P=(x,c,c,0),\qquad x=n-cD-cb\ge\beta.
$$

**The player to move at $P$ always wins.** Play $C_2$ if its child $H=(x-\beta,0,0,1)$ loses. If $H$ wins, its sole possible move $S_0$ must reach a losing board $L$. Thus $x\ge\beta+b\ge\alpha$. Instead play $C_1$ to $Q=(x-\alpha,0,b,0)$. At $Q$ the only moves are

* $S_2$ to $H$, which wins for its mover,
* possibly $S_0$ to a board from which $S_2$ reaches $L$, also a win for the mover of that board.

So $Q$ loses. This exhausts the possibilities without having to evaluate $H$.

The number of turns to account for before $P$ is $cb+c=b^2-1$. As $P$ wins, the initial player wins just when $b$ is odd, equivalently when $c$ is even. [Winner.lean](lean/Winner.lean) combines the two cases.

## The last exception

For $k\ge2$, $F-1$ gives $q=c$ and $t=c$, so the parity is that of $b^2-1$, the opposite of the eventual rule. For $k=1$, throughout $F-b\le n<F$ we have $q=c$ and $t=c-1$, giving $b^2-2$. At $F-b-1$ the count is $b^2-3$ (when $c=1$ this is $n=2$, with count 1). Hence the least threshold is $F-b$ for $k=1$ and $F$ otherwise. Expanding gives $b^3-3b+1$, $b^3-1$ and $b^3$ in order. [Cutoff.lean](lean/Cutoff.lean) and [Sharp.lean](lean/Sharp.lean) prove sharpness in both directions.
