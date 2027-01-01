# A win can return after a gap

Use the [two-player note's indexing, costs and moves](../winner-thresholds/PROOF.md). The argument here applies to cyclic play with $p\ge c+2$. Seats at a board are indexed relative to its mover. On passing to a child, a given player's index drops by one modulo $p$.

Write $A\Rightarrow i$ if seat $i$ can force the last move on board $A$. A terminal board credits seat $p-1$. At a live board, seat 0 needs one child forcing $p-1$. A positive seat $i$ needs **every** child to force $i-1$. At most one seat can force a win. Indeed, competing strategies would be required to succeed even in a play where both were followed. [Force.lean](lean/Force.lean) implements the definition and proves uniqueness by induction.

## The first choice

Consider $X=(x,c,z,0)$ with $x\ge\alpha$ and $0\le z<c$. Put $Z=(x-\alpha,0,z+1,0)$. The only possible moves are $C_1$ straight to $Z$ and, if affordable, $S_0$ to $Y=(x-b,b,z,0)$. From $Y$ the move $S_1$ also goes to $Z$. If $Z$ is live, its only move is $S_0$, and $Y$ can reach that same successor by $C_1$.

These facts completely characterize $X$.

* If $Z$ is terminal, seat 0 wins by $C_1$.
* If $Z$ is live, seat $i\ge2$ at $X$ would have to win at $Z$ in both seats $i-1$ and $i-2$, an impossibility.
* Seat 0 cannot force a win by choosing $Y$. That would require $Y\Rightarrow p-1$, hence $Z\Rightarrow p-2$ and also $S_0(Z)\Rightarrow p-2$ via $C_1$ at $Y$. Yet $Z\Rightarrow p-2$ requires $S_0(Z)\Rightarrow p-3$, since $p\ge3$.
* Seat 1 needs $Z\Rightarrow0$. This suffices. At $Y$ that player uses $C_1$ to reach the winning child of $Z$, which forces $p-1$.

Hence $X$ forces 0 exactly for $Z\Rightarrow p-1$, and forces 1 exactly for $Z\Rightarrow0$. The terminal case satisfies the same rule.

Write $B(m,z)=(m,0,z,0)$. Before reaching $X$ from $B(m,z)$ with $m\ge D$ there are $c$ forced moves $S_0$. Since $c+1<p$, the [transfer rule](lean/Reduction.lean) for $z<c$ is

$$
\begin{aligned}
 B(m,z)\Rightarrow c &\iff B(m-D,z+1)\Rightarrow p-1,\\
 B(m,z)\Rightarrow c+1 &\iff B(m-D,z+1)\Rightarrow 0.
\end{aligned}
$$

No other seat can force a win. Below $D$ with $z<c$, only $\lfloor m/b\rfloor$ unit moves occur.

## The full third box

When $z=c$, the first new possibility is $P=(x,c,c,0)$ with $x\ge\beta$. Only seat 0 can possibly force a win at $P$.

Suppose a positive seat $i$ could. Then $C_2$ gives $H=(x-\beta,0,0,1)$ forcing $i-1$. This cannot be terminal, so $x-\beta\ge b$. The two paths $C_1$ and $S_0,S_1$ to the same board again exclude $i\ge2$. Thus $i=1$, requiring both $H$ and $Q=(x-\alpha,0,b,0)$ to force seat 0.

But the only move at $H$ is $S_0$, reaching a board $L$ forcing $p-1$. At $Q$, the move $S_2$ goes to $H$ and cannot win for seat 0. The only other possibility, $S_0$, would have to produce a board forcing $p-1$. From there $S_2$ reaches $L$, so $L$ would have to force $p-2$. Contradiction. See [Pivot.lean](lean/Pivot.lean).

## Only two downstream seats matter

Take $1\le z\le c$ and let $a$ be as in the [statement](README.md). For $0\le m<a$ there are either zero or one forced moves from $B(m,z)$, with the change at $b$. This gives seats $p-1$ and 0 respectively.

For $m\ge a$ the possibilities are as follows.

* If $c=1$, we reach $P$ after one forced move, so only seat 1 can possibly win.
* If $c\ge2$ and $z=c$, below $cb+\beta$ the play has between 2 and $c$ forced moves. At or above it we reach $P$ after $c$ moves. Neither case allows 0 or $p-1$.
* If $c\ge2$ and $z<c$, below $D$ the play again has between 2 and $c$ forced moves. At or above $D$ only $c$ and $c+1$ are possible. The only match with $\{0,p-1\}$ is $c+1=p-1$, when $p=c+2$.

Consequently seat 0 wins at $B(m,z)$ exactly on $[b,a)$. At $B(m,1)$ the last bullet adds one possible return for $p-1$. By the transfer rule it happens exactly when $B(m-D,2)$ forces 0, thus on $[D+b,D+2b)$ for $c\ge2,p=c+2$. This is the [entire calculation](lean/Seats.lean).

Apply the transfer rule once at $B(n,0)$ to get the table. In each case the predecessor of the claimed cutoff has a forcing seat, including the case $a=b$ when the second interval is empty. [Result.lean](lean/Result.lean) proves the classification and both directions of minimality.
