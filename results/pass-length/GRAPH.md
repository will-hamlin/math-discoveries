# A counter shared by both players

Take a game graph on which every move lowers a nonnegative integer rank. Mark any subset of the edges. At a vertex $x$ with $n$ units in the counter a player may

* traverse an edge,
* spend one unit without moving, or
* traverse a marked edge and spend one unit in the same turn.

Spending a unit requires $n>0$. A player unable to move loses. Let $D(x,n)$ be the optimal length with a fast winner and a delaying loser. A position of even length loses.

**Theorem.** If the rank of $x$ is $h$, the winner is unchanged from $n$ to $n+2$ whenever $n+1\ge h$. Also

$$
D(x,n+2)=D(x,n)+2 \qquad (n\ge h).
$$

The first threshold is sharp for every $h\ge2$. The second is sharp for every $h\ge4$. It is enough to take the rank to be the maximum number of graph edges that can still be traversed.

For example, in slow Moore Nim with any positive move cap $k$, designate a pile as the counter. Mark every move on the remaining piles that uses fewer than $k$ piles. Their total is a valid rank. For $k=2$ one can save three more units when the distinguished pile is largest, by the [separate boundary argument](PROOF.md).

## The transfer step

Use $i\star j$ for the preferred successor length. Even beats odd, smaller even wins an even comparison, and larger odd wins an odd comparison. The operation is associative and commutes with adding an even number to both inputs. It gives a total preference ordering. Set $J(x,n)=D(x,n)\star D(x,n+1)$.

Suppose $x$ has an outgoing edge. At counter value $m+1$ let $U(m)$ be the best successor length among moves that traverse an edge. A marked edge to $y$ contributes $J(y,m)$ and an unmarked edge contributes $D(y,m+1)$. Directly from the rules,

$$
D(x,m+1)=1+\big(D(x,m)\star U(m)\big).
$$

Assume, for every neighbor $y$, that adding two to the counter adds two to $J(y,\cdot)$ at $m$ and $m+1$, and to $D(y,\cdot)$ at $m+1$ and $m+2$. Then

$$
U(m+2)=U(m)+2,\qquad U(m+3)=U(m+1)+2.
$$

We claim this implies the corresponding statements for $J(x,m+1)$ and $D(x,m+2)$. Put $p,a,b,c,d$ equal to the five consecutive lengths at $x$ starting at $m$, and $u=U(m)$, $v=U(m+1)$. Thus

$$
a=1+p\star u,\quad b=1+a\star v,\quad
c=1+b\star(u+2),\quad d=1+c\star(v+2).
$$

A fact about $v$ is essential. If $v$ is even then **either $p$ is odd and $p<v$, or $u$ is even and $u\le v$**.

Indeed an edge realizing $v$ from counter $m+2$ can leave the counter at $m+1$ or $m+2$. In the former case that same edge can be taken without spending a unit from $m+1$, giving the claim about $u$. In the latter case $D(y,m+2)=v$ is even. Both adjacent lengths are odd, since moving only on the counter connects consecutive positions. Consequently $J(y,m+2)=v$ and $J(y,m)=v-2$. The latter even value must be $D(y,m)$ because $D(y,m+1)$ is odd. The edge from $x$ at $m$ therefore gives an even option of length $v-2$, proving the claim about $p$.

Here is the short algebra check of $d=b+2$ and $c\star d=(a\star b)+2$.

* If $a$ is even then $p,u$ are odd and $a=1+\max(p,u)$. The odd value $b$ is $a+1$ unless $v$ is even and $v<a$. In that exception $p<v$, hence $u=a-1$. In both cases $c=a+2$ and then $d=b+2$.
* If $a$ and $v$ are odd then $b=1+\max(a,v)$ is even. The odd value $c$ lies between $a+2$ and $b+1$. This follows immediately if $u$ is odd, and otherwise from $u\ge a-1$. Hence $d=1+\max(c,v+2)=b+2$. The two preferred lengths are $b$ and $d$.
* If $a$ is odd and $v$ is even, the fact about $v$ forces $u$ even. Now $b=v+1$, $c=u+3$ and $d=v+3$ are odd. If $p$ is odd then $a=u+1$. If $p$ is even then $a\le u+1$ and $u\le v$. In either case $\max(c,d)=\max(a,b)+2$.

At a vertex without outgoing edges the length is simply $n$. This completes the [transfer step](lean/Transfer.lean). See [Choice](lean/Choice.lean) for the arithmetic and [Arena](lean/Arena.lean) for the recurrence.

## Induction on rank

We prove that adding two units adds two to $J(x,m)$ and $D(x,m+1)$ whenever $m+1\ge h$. For $m\ge1$ use the transfer step at $m-1$. Each smaller rank is at most $m$, so the induction hypothesis supplies both pairs of assumptions. For $m=0$ only ranks zero and one remain. At an active rank-one vertex all neighbors are terminal. If there is a marked edge, the first four lengths are $1,1,3,3$. Otherwise they are $1,2,3,4$. Both rows satisfy the assertion.

This proves the length result, including the trivial rank-zero case. To recover the winner, note that $D(x,m+1)$ and $D(x,m+3)$ already have equal parity. If both are even then the preceding lengths are both odd. If both are odd then the parity of each preceding length agrees with that of its corresponding $J$. This gives the [winner result](lean/Height.lean) one unit earlier.

## Examples attaining the bounds

Vertex 0 has no edges. Every positive odd vertex has an unmarked edge to 0. Every vertex $h\ge2$ has a marked edge to $h-1$. This is a graph of height $h$ when started at $h$. The table gives $D(h,n)-n$.

| Vertex | Condition | Difference |
|---|---|---|
| 0 | always | 0 |
| even $h\ge2$ | $n<h$ | 2 |
| even $h\ge2$ | $n\ge h$ | $h-1$ for even $n$, $h$ for odd $n$ |
| odd $h$ | even $n$ | 1 |
| odd $h$ | odd $n<h$ | 2 |
| odd $h$ | odd $n\ge h$ | $h$ |

At counter zero the values follow by taking the edge to 0 when present, or the unique edge otherwise. For the step from $n$ to $n+1$, take the best of the preceding value, $J(h-1,n)$ when $h\ge2$, and $n+1$ when $h$ is odd, then add one. Substituting the rows gives the displayed values. The [formal calculation](lean/Tight.lean) checks both parities and all transitions across $n=h$.

Comparing $h-2$ and $h$ shows a change of winner for every $h\ge2$. At even $h\ge4$, the lengths at $h-1$ and $h+1$ differ by $h$.

For odd height $h\ge5$, add a new vertex with a single unmarked edge to the even vertex $r=h-1$. Its length is $n+3$ for $n\le r$ and $n+r+1$ for $n>r$. This follows by taking the better of the new vertex’s preceding length and the length at $r$ with the current counter, then adding one. The difference from $h-1$ to $h+1$ is $h-1$.
