# Common periods and their starting points

Use the notation of [Brouwer, Horváth, Molnár-Sáska and Szabó](https://research.tue.nl/files/1993931/624288.pdf). For $q\ge r$, write $p=f(q,r)$ for the unique positive number for which $(p,\min(q,p),r)$ is losing. An ordinary board $(p,q,r)$ with $p\ge q$ is losing exactly when $p=f(q,r)$. Write $D(q)=f(q,q)$.

A row $r$ is live if $f(q,r)>q$ for every $q\ge r$. Define the nonnegative offset $a(q,r)=\max(0,f(q,r)-q)$. For $n\ge1$ let $T(n,N,P)$ mean that $a(q+P,r)=a(q,r)$ for every $r<n$ and $q\ge N$. We only use thresholds $N\ge n-1$ for this interpretation.

## Theorem

Let $g(i)$ be the largest order of a permutation of $i$ objects. Put

$$
B_n=\prod_{i=1}^n g(i),\qquad C(n,P)=2n+n^6P.
$$

1. For some $1\le P\le B_n$, $T(n,C(n,P),P)$ holds.
2. If $P>0$ and $T(n,t,P)$ holds for some $t$, then $T(n,C(n,P),P)$ holds.
3. A row $r$ that is not live is constant at a value $v\le2r$ for all $q\ge v$. For a live row the offset equation says exactly that $f(q+P,r)=f(q,r)+P$.

The third claim concerns the encoding. A constant row has no losing board with $q>v$. The first two claims include the **least** eventual common period. Part 2 can be much stronger than substituting $B_n$.

## 1. From legal moves to a set of offsets

Here are the game facts used below. See [Game](../chomp-growth/lean/Game.lean) for the encoding, [Opening](../chomp-growth/lean/Opening.lean) for the diagonal and starting points, and [Rows](lean/Rows.lean) for the reduction. The first two files reprove earlier results, including the opening theorem of [Sheiner](https://arxiv.org/abs/2605.23837).

* The earlier answers for row $r$ are $f(j,\min(j,r))$ for $0\le j<q$. This starts on the diagonal and turns onto row $r$. The earlier answers in column $q$ are $f(q,b)$ for $0\le b<r$.
* Every $x$ with $r<x<f(q,r)$ occurs in one of those lists. Indeed the shorter board $(x,\min(q,x),r)$ is winning by uniqueness of the encoding. A winning bite in its top row would give a second encoding of the original cell. So a winning bite is in its middle or bottom row, giving exactly one of the two lists. Formally this is `Chomp.cover`. For $0<x\le r$, the opening classification gives either $x=D(j)$ with $j<x$, or $f(x,b)=x$ for some $b<x$. In the second case $f(q,b)=x$ by freezing. Hence **every** smaller positive integer occurs, so $f(q,r)\le q+r+1$ by counting.
* At a live cell the answer is absent from both lists. Equal values at two such row or column positions would give a legal bite from a losing board to a losing board. The diagonal part of the history is covered by the same argument.
* If a row ever has $f(q,r)\le q$, it has a start $f(v,r)=v$ and then stays at $v$. By propagation $v$ appears in column $r$ at an index smaller than $r$, so $v<D(r)\le2r+1$. Thus $v\le2r$.

Suppose now that row $r$ is live and that the earlier rows have common offset period $P$ from some column $s\ge2r+1$. Just before column $q\ge s$, keep the set

$$
H_q=\{f(j,\min(j,r))-q:0\le j<q,\ f(j,\min(j,r))\ge q\}.
$$

Put $m=r+1$ and $a_q=f(q,r)-q$. The ceiling gives $H_q\subseteq\{0,\ldots,m-1\}$, $1\le a_q\le m$. The pick $a_q$ is vacant. Zero is occupied because $q$ must occur in one of the two lists and a start in an earlier row would have $q\le2r$. The update is

$$
H_{q+1}=\{i-1:i\in H_q\cup\{a_q\},\ i>0\}.
$$

If $q,u\ge s$ have the same residue modulo $P$ and $a_u<a_q$, the smaller candidate $q+a_u$ must have occurred in the history or in the column at $q$. The column is impossible. Its positive offset $a_u$ would also occur in the column at $u$, clashing with $f(u,r)$. Thus $a_u\in H_q$.

These are exactly the hypotheses of the [moving-set lemma, §2](../eight/PROOF.md). Its proof needs no condition on the number of occupied slots beyond the update. For clarity, the mechanism is as follows.

1. The intersection size of any two states in equal phases never decreases under simultaneous evolution. If each contains the other's distinct pick, it increases.
2. Sum the intersection sizes against the next $m^2$ phase samples, counting the current one. The sum lies between zero and $m^3$. Within $m^3+1$ consecutive blocks of length $m^2P$ one block has no increase. Its start is at most $m^5P$ steps away.
3. During this block, at each phase the occupied slots among that phase's picks form exactly the prefix below the current pick. Insertion and shift are therefore a fixed permutation of the $m$ bits per phase. Any two bits return together within $m^2$ iterations of the composed permutation. This permits the prefix rule to be extended by one step, hence forever. The [two-bit argument](../eight/lean/Pairs.lean) and [extension](../eight/lean/Forever.lean) handle the end slots as well.

We obtain a permutation $\sigma$ on $m$ slots such that from some column at most $s+m^5P$, row $r$ has period $\operatorname{ord}(\sigma)P$. It is a multiple of the earlier period, so all earlier rows retain it. For a frozen row use the identity permutation and no delay.

## 2. Induction on the number of rows

Start with the empty family and period one. Suppose the first $n$ rows have period $P$ from $C(n,P)$. Apply §1 with $r=n$ and $s=C(n,P)+1$. For some $P'=\operatorname{ord}(\sigma)P$,

$$
P\le P'\le g(n+1)P,\qquad
C(n,P)+1+(n+1)^5P\le C(n+1,P)\le C(n+1,P').
$$

The middle inequality follows from $n^6+(n+1)^5\le(n+1)^6$. This proves part 1.

For part 2 repeat the induction with the specified $P$. It is an eventual period for the smaller family, so the induction hypothesis applies. The same step gives a period $P'$ for the larger family from some $N\le C(n+1,P)$. To establish the smaller shift $P$ at any $q\ge N$, translate both $q$ and $q+P$ forward by the same sufficiently large multiple of $P'$. There the shift $P$ is valid by assumption. Translate back. This is `exchange` in [Cascade](lean/Cascade.lean).

The same translation argument gives the usual statement for least periods. For an eventually periodic sequence, its shifts preserving a sufficiently late periodic word form a subgroup of the integers. Its least positive element divides every positive period. Hence the least common period is the lcm of the individual least periods, taking period one for a frozen row.

## 3. Size of the bound

A permutation on at most $n$ letters has at most $\lfloor\sqrt{2n}\rfloor$ distinct cycle lengths, since their sum is at least $1+\cdots+k$ if there are $k$. Its order is the lcm of the lengths, at most their product after removing repeats. Thus $B_n\le n^{n\lfloor\sqrt{2n}\rfloor}$. See [Orders](../eight/lean/Orders.lean) and `budget_bound` in [Cascade](lean/Cascade.lean).

For a more precise comparison use [Landau's theorem](https://arxiv.org/abs/0803.2160), $\log g(i)\sim\sqrt{i\log i}$. Summing gives

$$
\log B_n\sim\tfrac23n^{3/2}\sqrt{\log n}.
$$

For example, compare increments of the two sides using the derivative of the right side and apply Stolz–Cesàro. The polynomial factor in $C(n,B_n)$ changes its logarithm by only $O(\log n)$. In contrast, the logarithm of [Nguyen's closed-form estimate](https://si-dan.com/docs/chomp-preperiod-bound-2611.00742v3.pdf) with $r=n-1$ is $(\log 2)n^2/2+O(n\log n)$ by the elementary central-binomial bounds $2^i/(i+1)\le\binom{i}{\lfloor i/2\rfloor}\le 2^i$. This is an asymptotic comparison of unconditional estimates. Data-dependent or small-row estimates can be much better.

## 4. Checking the examples

[The finite verifier](verify.py) builds the absolute table by the least-available-positive-integer rule and checks the losing boards against legal moves through width 48. It then works with the joint state of all rows before a column. A row already frozen before that column is recorded by a special symbol. For each other row the state is $H_q$. Starting at row zero, take the least **nonnegative** offset missing from both the history and the offsets already used in this column. This is exact because an unfrozen row has $f(q,r)\ge q$ and every smaller positive integer is accounted for. A pick of zero uses that offset for this column and freezes the row for the next one. Older frozen values are below $q$ and can be ignored.

This joint update does not depend on the column number. The state for rows $0,\ldots,120$ agrees before columns 170 and 172. The state through row 402 agrees before 571 and 575. The last-row words are respectively $(72,70)$ and $(236,237,237,234)$. No nonzero shorter rotation preserves either word. The preceding offsets are 3 and 233, which disagree with the required preceding symbols 70 and 234. This proves the stated onsets and least common periods by finite state return.

To compute $g(n)$ the verifier chooses at most one power of each prime, maximizing their product within total cost $n$. Splitting a cycle into its pairwise coprime prime powers costs no more than its length, and keeping only the largest power of each prime preserves the lcm. Conversely each selected power can be its own cycle, padded with fixed points. The verifier checks this calculation against all partitions through 25.
