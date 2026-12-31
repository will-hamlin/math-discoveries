# The exact cost of a whole range

[Example](README.md) · [Statement in the source](https://arxiv.org/pdf/1504.06926v2#page=15) · [Scope](STATUS.md)

A move lowers at least one coordinate of $(a,b,c)$ and never raises one. At least one of $b,c$ must stay fixed. The value $G$ is the least nonnegative integer missing among the values after one move. Call a position **full** if $G=a+b+c$. We write $\oplus$ for bitwise xor.

## 1. Two elementary observations

The sum drops on every move, so induction gives $G\le a+b+c$. At $a=0$ ordinary Nim gives $G=b\oplus c$. Raising $a$ by one preserves all options and makes the old position an option as well. Therefore

$$
G(a,b,c)\ \ge\ a+(b\oplus c).
$$

In particular $G(a,0,c)=a+c$.

**Filling a row.** Fix $a,c$. If $G(a,j,c)\ge c$ for every $0\le j\le B$, then all those positions are full.

Induct on $j$. The case $j=0$ holds already. At $j>0$, all values below $c$ are options by the assumed bound and the definition of mex. Lowering $j$ to zero and choosing any auxiliary size from $0$ to $a$ covers $c$ through $c+a$. The smaller rows with auxiliary size $a$ cover $c+a$ through $c+a+j-1$ by induction. This proves the assertion.

## 2. The boundary argument

Let $M$ be a power of two, $b<M$ and $T$ any nonnegative multiple of $M$. The map $v\mapsto v\oplus b$ permutes each aligned block of length $M$, since it changes only bits below that scale.

**If $T\le c+a$, then $G(a,b,c)\ge T$.** Suppose the value were smaller. For $i=0,\ldots,a$, put

$$
v_i=G(i,b,c),\qquad t_i=v_i\oplus b.
$$

The $v_i$ increase strictly, so all $a+1$ indices $t_i$ are distinct and below $T$. Each satisfies $t_i\ge c$. Indeed, if $t_i<c$ we could move to $(0,b,t_i)$, whose value is $b\oplus t_i=v_i$. A position cannot move to its own value. This would put $a+1$ distinct indices in $[c,T)$, which has at most $a$ slots.

**Conjecture 3.** If $T-a\le c\le T+a$, every $b<M$ gives a full position. For $c\le T$, the boundary argument gives $G\ge T\ge c$. For $c\ge T$, block preservation gives $b\oplus c\ge T$, hence $G\ge T+a\ge c$. Apply the row observation. This proof needs neither $b\le c$ nor the lower restriction $M/2<b$ from the conjecture. The restriction $b<M$ remains essential. For instance $G(1,4,20)=17$ at the boundary $T=20$ of a block of length four.

## 3. A witness below the threshold

We include a self-contained proof of the needed part of the known power-of-two row formula. Let $p$ be a power of two, $T$ a multiple of $2p$ and

$$
T+p\le c,\qquad c+a<T+2p.
$$

Then **$G(a,p,c)=a+c-p$**. The xor lower bound gives at least this value because toggling the $p$ bit subtracts $p$. To prove equality, set $v=a+c-p$ and show that no move has value $v$. Here $T\le v<T+p$.

Induct on $a+c$ simultaneously for all aligned $T$. Reducing the middle pile leaves $c$ fixed and preserves the high bits at scale $p$, so the xor lower bound is at least $T+p$. Otherwise the new position is $(i,p,z)$ with $i\le a$, $z\le c$ and $i+z<a+c$.

* For $z\ge T+p$ the induction hypothesis gives $i+z-p<v$.
* For $T\le z<T+p$ toggling the $p$ bit gives at least $T+p$.
* For $z+p<T$ the upper bound is $i+p+z<i+T\le v$.
* This leaves $T-p\le z<T$, so $T\ge 2p$. If $z+i\ge T$, the boundary theorem makes the new position full, of value $i+p+z\ge T+p$. If $z+i<T$, use induction at the preceding aligned boundary $T-2p$. The value is $i+z-p<T$.

Thus $v$ is missing and the formula follows.

## 4. Why one test suffices

Let $M$ be the first power of two strictly above $B$ and write $c=T+r$ with $M\mid T$ and $0\le r<M$. If $r=0$, Section 2 works for every $a$. This includes $B=0$.

Otherwise let $p$ be the largest power of two at most $r$. Then $p\le M/2\le B$ and $2p\mid M$.

* If $a<2p-r$, the test pile $b=p$ misses the sum by $2p$ by Section 3.
* If $a\ge 2p-r$, apply Section 2 to the boundary $T+2p$ at scale $2p$. This gives $G(a,b,c)\ge T+2p$ for $b<2p$. For $2p\le b\le B$, the xor $b\oplus c$ stays in the $M$-block starting at $T$ and lies outside its first $2p$ entries. Indeed, the xor of two numbers in that initial aligned subblock is below $2p$. The lower bound again gives $G\ge c$.

The row observation finishes the proof. For a zero remainder any allowed pile works as a test. The [Lean statement](lean/Window.lean) selects 1 when $B>0$ and 0 when $B=0$.

The result concerns the entire range $0\le b\le B$. At a smaller auxiliary size, some individual rows can still be full.
