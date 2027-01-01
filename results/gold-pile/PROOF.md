# A formula for the gold pile

On a color move, take from 1 to $k$ counters in total, of which at most $a$ are red. All others are blue. Here $1\le a\le k$. Add a separate pile of gold. If you prefer, spend your whole turn taking any positive number of gold counters. Last move wins.

## Theorem and algorithm

Given $x$ red and $y$ blue, put

$$A=a+1,\quad B=k+1-a,\quad L=k+1=a+B,$$

$$q=\min\left(\left\lfloor\frac{x+y}{L}\right\rfloor,\left\lfloor\frac yB\right\rfloor\right),
\qquad t=x+y-qL,\qquad v=y-qB.$$

The unique losing gold count is

$$\boxed{G(x,y)=\min(t,Av+(t\bmod A)).}$$

This is the full Sprague-Grundy function of the two-color game. Adding $a$ red and $B$ blue increases $q$ by one, leaving $t,v$ and $G$ unchanged. The full range of $G$ is $0$ through $AB-1$. For $a<k$ we characterize all the boards achieving that maximum below.

For example $a=2,k=4$ gives $A=B=3,L=5$. With $(6,2)$ the parameters $(q,t,v)$ are $(0,8,2)$, so the losing gold count is eight. With $(1002,1025)$ they are $(341,322,2)$ and the answer is seven.

### What to take

If the gold count $z$ is higher than $G$, remove the excess gold. If it is lower, set $c=\lfloor z/A\rfloor$ and make one of the following moves.

| Condition | Red removed | Blue removed |
| --- | ---: | ---: |
| $t+c<z+v$ | 0 | $t-z$ |
| $t+c\ge z+v$ | $(t+c-z-v)\bmod A$ | $v-c$ |

The [Python implementation](verify.py) uses a fixed number of integer operations.

## Proof

We show that every number below $G$ is reachable in a color move and that $G$ itself is absent among the options. This is the defining minimum-excluded-value rule. It also proves the gold statement directly. When gold and $G$ match, any move breaks the match. Otherwise the strategy above makes them equal. All games terminate and the empty position is a match.

Write $F(t,v)=\min(t,Av+(t\bmod A))$. We will use

$$F\le t,\quad F<A(v+1),\quad F\equiv t\pmod A,\quad
F<t\ \Longrightarrow\ F\ge Av.$$

In particular if $F(t,v)=F(w,u)$ with $t<w$, then $u\le v$. The block count $q$ is characterized by $t,v\ge0$ and at least one of $t<L$ or $v<B$.

### All smaller labels are reachable

Take $z<F(t,v)$ and let $c=\lfloor z/A\rfloor$. Then $z<t$ and $c\le v$. The proposed moves retain the same $q$. Their residual total and residual blue count stay nonnegative and can only decrease.

* If $t+c<z+v$, removing $t-z$ blues leaves residual total $z$ and residual blue count $u=v+z-t>c$. Thus $F(z,u)=z$.
* Otherwise put $D=t+c-z-v$ and $i=D\bmod A$. Remove $i$ red and $v-c$ blue. This leaves residual total $w=z+A\lfloor D/A\rfloor$ and residual blue count $c$. The remaining red count is $qa+w-c\ge0$, since $w\ge z\ge c$. Hence the reds exist. As $w\equiv z\pmod A$ and $w\ge z$, we have $F(w,c)=z$.

Both moves take at most $a$ reds. The total taken is at most $t$ and at most $a+v$. One of these bounds is below $L$. A zero move would leave the label unchanged, contrary to $z<G$.

### A move cannot keep its label

Let the child have block count $p$ and residuals $w,u$. Then $p\le q$. Suppose the labels are equal. In particular $w\equiv t\pmod A$.

If $p=q$, we have $w<t$ and $u\le v$. Equality of labels forces $v\le u$ as well. Thus the move took only red, between 1 and $a$, contradicting the congruence.

If $p<q$, put $n=q-p-1$. The move took less than $L$, so $w-t>nL\ge nA$. Now equality of labels forces $u\le v$. If the move took $i$ red, comparing red counts gives

$$w-t=(n+1)a-i+u-v\le(n+1)a<(n+1)A.$$

This puts $w-t$ strictly between consecutive multiples of $A$, again impossible.

### Maximum and all ties

If $v<B$, then $F<A(v+1)\le AB$. Otherwise $F\le t<L\le AB$. At $(aB,B-1)$ we have $q=0,t=AB-1,v=B-1$, attaining $AB-1$. Every lower value occurs on a follower of this position by reachability.

If $B\ge2$, then $AB-1\ge L$. Attaining $AB-1$ therefore requires $v=B-1$ and $t=AB-1+Aj$ for some $j\ge0$. Conversely these conditions give the maximum. Returning to the original coordinates, **all** such pairs are

$$(x,y)=(aB+qa+Aj,\ B-1+qB),\qquad q,j\ge0.$$

In particular six red and two blue is the unique smallest mix needing eight gold in the puzzle. When $B=1$ only the total matters, and $G=(x+y)\bmod L$.

## Lean correspondence

[Pairs.lean](lean/Pairs.lean) defines legal moves and the formula. [Distinct.lean](lean/Distinct.lean) excludes equal labels and [Reach.lean](lean/Reach.lean) constructs every smaller label. [Grundy.lean](lean/Grundy.lean) proves the mex property, uniqueness, symmetry and maximum. [Gold.lean](lean/Gold.lean) starts with the recursive losing predicate of the combined game and proves exactly which gold count loses. [Extreme.lean](lean/Extreme.lean) classifies all ties. [Reproduction instructions](README.md#check-it) include a negative control.
