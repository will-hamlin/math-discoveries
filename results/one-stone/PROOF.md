# Testing periodicity on the original game graph

Consider normal-play impartial games of finite depth. A sequence of games may be viewed as roots $x_n$ in one directed acyclic graph by taking a disjoint union. Edges point from positions to options.

Let $V_k(x)$ be the Grundy value at $x$ with an auxiliary Nim heap of size $k$. One may reduce the heap, move to a child of $x$, or do both. Thus

$$
V_k(x)=\operatorname{mex}\left(
\{V_i(x):i<k\}\cup\{V_i(y):x\to y,\ 0\le i\le k\}
\right).
$$

Increasing $k$ keeps all the old options and adds the old value, so $V_k(x)$ is strictly increasing in $k$. The bound $V_k(x)\le k+d(x)$ follows by induction on total depth, where $d(x)$ is the maximum number of moves from $x$ without the extra heap.

## 1. Two tests that are necessary and sufficient

Start a counter at zero at every vertex. Let $b_t(x)$ be its value just **before** round $t$, starting at $t=0$. Each round uses the original graph.

1. Keep the arrows $x\to y$ with $b_t(y)\le b_t(x)$.
2. Select a vertex exactly when none of its remaining children is selected. Processing children first makes this unique. The selected set is the kernel of the retained graph.
3. Increment all selected counters simultaneously, by one.

**Criterion.** Every fixed $k\ge0$ gives an eventually periodic sequence $V_k(x_n)$ in $n$ if and only if both conditions below hold.

* For each round $t$, the counts $b_t(x_n)$ are eventually periodic in $n$.
* For each $k$, some single round $t$ has $b_t(x_n)>k$ for every $n$.

Each round needs a single counter and selection bit per vertex. The first test has finite alphabets since $b_t\le t$. The second prevents the rounds needed for a given number of selections from going to infinity. Section 3 shows why it is needed.

**Proof.** At the beginning of round $t$ the first $b_t(x)$ values at $x$ are strictly below $t$ and the next is at least $t$. This holds initially. Suppose it holds, and set $i=b_t(x)$. In the mex for $V_i(x)$ the earlier values at $x$ cannot supply $t$. A child $y$ can supply it exactly when $b_t(y)\le i$ and $V_{b_t(y)}(y)=t$, by strict increase. Working up from the leaves proves that $V_i(x)=t$ exactly at the selected vertices. Incrementing those counters preserves the assertion. We obtain

$$
k<b_t(x)\quad\Longleftrightarrow\quad V_k(x)<t.
\tag{1}
$$

If all value sequences repeat, $b_t$ on the roots is determined by the first $t$ of them. A finite family has a common eventual period. Each single sequence is bounded, giving the second test. Conversely take a round $t$ as in the second test. The first $t+1$ counter sequences have a common eventual period by the first test. Equation (1) recovers $V_k$ from those counts, proving sufficiency. $\square$

In particular, if every root has at most $\Delta$ children, then $V_k\le k+(k+1)\Delta$ by counting options. One can drop the second test entirely. This applies even when there is no depth bound common to the roots.

## 2. A formula when all ordinary values are 0 or 1

Assume $V_0(x)\le1$ at **every reachable position**. Across every edge the ordinary values differ and hence alternate. Following a longest play to a terminal vertex shows $V_0(x)=d(x)\bmod2$. In particular the depths on an edge have opposite parity, even when the decrease exceeds one.

**Theorem.** With $d=d(x)$,

$$
\boxed{V_k(x)=f(k,d)=k+\min\{d,\ k+((k+d)\bmod2)\}.}
$$

**Proof.** Induct on $k+d$. At $k=0$ this is the ordinary parity formula. For $k>0$, the proposed number cannot be reached.

* At the same vertex smaller auxiliary sizes have smaller proposed values, directly from the formula.
* At a child of depth $e<d$ with auxiliary size $i<k$, the value is at most both $i+e$ and $2i+1$. These are below $k+d$ and $2k$, respectively.
* With size $k$ unchanged, the value at the child has parity $k+e$, opposite to that of $f(k,d)$.

For the reverse bound strict increase gives $V_k(x)>f(k-1,d)$. Usually $f(k,d)=f(k-1,d)+1$. The only exception is $d\ge k+1$ with $d+k$ odd. Then the two numbers are $2k+1$ and $2k-2$. A longest-play child has depth $d-1$ and with heap sizes $k-1,k$ supplies $2k-1,2k$. This fills both gaps. $\square$

Two positions have the same value at size $k$ exactly when their pairs

$$
\big(\min(d,k),\ d\bmod 2\big)
$$

agree. Indeed depths below $k$ give the distinct answers $k+d<2k$ and larger depths give $2k$ or $2k+1$. Therefore one test at $k$ determines all smaller tests. For every fixed $k$ to be periodic it is necessary and sufficient that depth parity and the indicator of **each exact depth** be eventually periodic. One direction uses the pair at $k=d+1$ for each depth of interest. The reverse direction combines finitely many indicators at a time.

Nevertheless, for every $K$, forced plays of lengths $K$ and $K+2$ agree for all heap sizes up to $K$. At size $K+1$ their answers are $2K+1$ and $2K+3$. Assigning the first path exactly at powers of two gives the counterexample on the [opening page](README.md). No period $p>0$ can work, since for arbitrarily large $2^r>p$ the index $2^r+p$ lies strictly between consecutive powers.

## 3. Why a third value changes the picture

Use $T,U,A_n,B_n$ from the [opening page](README.md). The ordinary values are $0,1,0,2$ respectively by induction. The values at $T,U$ with one stone are $1,2$.

At $A_n$ with one stone, taking the stone alone supplies 0, while moving to $U$ with or without taking the stone supplies 1 and 2. At $B_n$ the moves to $T,U$ supply 0, 1 and 2. In either case the earlier positions in the opposite row with their stone intact supply exactly $3,\ldots,n+2$ by induction. All remaining options have value at most 2. Thus the mex is $n+3$ in both rows.

Both positions have depth $n+2$, so the depth bound is attained. Strict increase and the depth bound then force $V_k=n+k+2$ for every $k\ge1$. In particular no positive heap size gives an eventually periodic sequence. On the other hand, for each fixed $t>0$ we have $b_t(A_n)=1$ for all sufficiently large $n$ by (1). The first test by itself would pass. The binary theorem proves that three ordinary values are the minimum possible for such unbounded growth.
