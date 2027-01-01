# Two positive-density results for three-row Chomp

We play with the poison at the top left. A bite shortens a row and caps each later row at that new length. A position is losing if it has no safe move to another losing position. A bite that takes the poison loses immediately.

Write $D(q)$ for the unique $p$ such that $[p,q,q]$ is losing, and $A(q)$ for the number of widths $1\le p\le q$ at which the winning move from $[p,p,p]$ bites the bottom row. These are the diagonal and the count of starts in the notation of [Brouwer, Horváth, Molnár-Sáska and Szabó](https://research.tue.nl/files/1993931/624288.pdf#page=9).

## Result

For each fixed integer $K\ge0$, both sets

$$
U_K=\{q\ge0:1000D(q)>1621q+K\},\qquad
V_K=\{q\ge0:500A(q)>191q+K\}
$$

have **positive lower natural density**. In fact, for $T=2^{300000}$ and $N\ge KT$, each contains at least $\lfloor N/T\rfloor$ elements of $[0,N)$. Stronger numerical bounds hold for the lower logarithmic densities, respectively $1/62535$ and $1/2950$.

In particular, both $D(q)-1.621q$ and $A(q)-0.382q$ are unbounded above. Each conclusion holds separately. We make no assertion about their intersection. The predicted limits of $D(q)/q$ and $A(q)/q$ are $1+1/\sqrt 2$ and $\sqrt 2-1$. Neither limit is assumed or proved.

The proof uses finite sums with a shift $k$. Taking $k$ large lets the estimates detect the frequency of large values arbitrarily far out. [Lean](lean/Main.lean) proves the finite inequalities, including the density bound, directly from the moves. The statements about limits of the densities follow by division.

## 1. The table and the old counting facts

Use columns $q$ and rows $0\le r\le q$. Write $f(q,r)=p$ if $[p,\min(p,q),r]$ is losing. We require $p>r$ and use $D(q)=f(q,q)$. The capped convention records a shorter board repeatedly once a row is constant.

Here are the input facts. The [prior work notes](STATUS.md) identify the results of earlier authors. The formal proof reconstructs them locally.

* Each cell exists and is unique. A smaller valid top length is a legal top cut from a larger one. For existence, start with the top length so large that no cut in either of the two lower rows can win. This is possible because each of the finitely many resulting lower-row pairs forbids at most one top length. Either this board loses, or a winning top cut supplies the desired value. A top length at most $r$ would give a rectangle of three equal rows, which always admits a winning opening. See [Game.lean](lean/Game.lean) for the cap on both rows.
* In column $q$, the $q+1$ entries are distinct and the diagonal is the maximum. The diagonal values are distinct. For a value $p$ above the row index with $p<f(q,r)$, a winning reply on the board of top length $p$ must shorten one of the two lower rows. This is the covering rule. If the maximum were in row $b<q$, apply the covering rule there to each $p=f(q,i)$ with $b<i\le q$. A third-row reply is impossible by column uniqueness. A second-row cut to $t\le b$ would give $D(t)=p$, also accessible from the losing board in row $i$. Hence $f(t,b)=p$ for a distinct $b<t<q$ for each $i$, one place too few. See [Opening.lean](lean/Opening.lean).
* There is exactly one winning bite on each positive-width three-row rectangle. [Sheiner's theorem](https://arxiv.org/pdf/2605.23837v2) partitions the positive integers into diagonal values and **starts** $p$ with $f(p,s)=p$ in a unique row $s<p$. A start makes $f(q,s)=p$ forever for $q\ge p$. These are called finite rows. Rows without a start are called permanent here. An entry $f(q,r)\le q$ is necessarily a start that has already become constant in that row.
* A start $p$ in row $s$ satisfies $p<D(s)$. For $q<p$, it occurs once in column $q$ exactly when $D(q)>p$. The count of such columns is $A(p)$, since each diagonal at most $p$ has index below $p$. Each earlier row $r<s$ is already constant at a smaller value by time $p$ or has used $p$ in a column before $p$. This follows by applying the covering rule in column $p$ to row $r$, since $p$ is neither a diagonal nor the entry of any other row in that column. See [Opening](lean/Opening.lean), [Frequency](lean/Frequency.lean) and [Minima](lean/Minima.lean).

These facts give the following three estimates.

$$
2q+1-A(q)\le D(q)\le 2q+1,\qquad 2A(q)\le q. \tag{1}
$$

Indeed column $q$ contains exactly $A(q)$ entries at most $q$, so at least $q+1-A(q)$ distinct values exceed $q$. Every positive integer below $D(q)$ belongs to the preceding diagonals or the preceding entries in column $q$, giving the upper bound. Consequently the first $\lceil q/2\rceil$ diagonal values are at most $q$, proving the count estimate.

At most $(t+1)/2$ of the rows $r<t$ are permanent. To see this, take the least start $p$ whose row is at least $t$. Such starts exist by (1) and the partition, or by the [row minimum argument](lean/Minima.lean). Each permanent row below $t$ previously used $p$. Thus there are at most $A(p)$ such rows. Each of the $A(p)-1$ smaller starts occupies a different finite row below $t$. Combining these counts gives the bound.

For context, (1) already gives $\limsup D(q)/q\ge\varphi$, the golden ratio. A global bound $D(q)\le c q+O(1)$ with $c>1$ forces $A(x)\le(1-1/c)x+O(1)$ by counting early diagonals. Thus $c\ge1+1/c$. Similarly, if $A(q)\le a q+O(1)$ with $0\le a<1$, then $D(q)\ge (2-a)q-O(1)$ and $a\ge 1-1/(2-a)$, so $a\ge (3-\sqrt 5)/2$. The two thresholds here exceed those elementary values.

## 2. Matching repeated labels

Fix integers $k\ge1$ and $N\ge0$. All sums over dates use $0\le t<N$. Put

$$
h_t=t+k,\quad m_t=1/h_t,\quad w_t=m_t-m_{t+1}=\frac{1}{h_t(h_t+1)},\quad
L=\sum_t m_t,\quad X=\sum_t m_{D(t)}.
$$

A slot $(r,t)$ has $r<t$ and $f(t,r)>t$. There are exactly $t-A(t)$ slots at date $t$, the number of diagonal values at most $t$. Their total weight is

$$
W=\sum_t (t-A(t)) w_t\le X. \tag{2}
$$

In fact a diagonal $D(i)$ contributes at most $\sum_{t\ge D(i)}w_t=m_{D(i)}$, and every contributing $i$ is below $N$.

When $t<q<N$ and $f(q,r)=D(t)$, match $(r,t)$ to $(r,q)$. The first row index satisfies $r<t$, since cutting the second row to $t$ would otherwise give a losing reply. Also $q<D(t)$ since a diagonal is never a start. Both endpoints are slots, because a constant row cannot later carry a diagonal. On each row the sources are distinct and the destinations are distinct. Reusing a source would repeat a nonconstant value on that row. Reusing a destination would violate diagonal injectivity. At a fixed $t$, the destination dates $q$ are distinct by column uniqueness.

Let $B$ be the sum of the matched source weights, $R$ its part on finite rows, and $\Delta$ the sum of $w_t-w_q$ over finite-row matches only. The permanent-row bound gives

$$
R\ge B-L/2,\quad\text{since}\quad (t+1)w_t\le m_t. \tag{3}
$$

See [Slots](lean/Slots.lean) and [Match](lean/Match.lean).

## 3. Two estimates for the same weight change

For $e$ finite-row edges leaving date $t$, the largest possible destination weight comes from $t+1,\ldots,t+e$. Write $x=h_t$. Then

$$
\begin{aligned}
\sum_{\text{these edges}} (w_t-w_q)
 &\ge e w_t-\left(\frac1{x+1}-\frac1{x+1+e}\right)\\
 &= w_t\frac{e(e+1)}{x+1+e}
 \ \ge\ \frac{19 e w_t-m_t}{100}.
\end{aligned}
$$

For the last inequality, multiply by $100(x+1+e)/w_t$. The difference is $(9e-x)^2+82e+2x+1\ge0$. Summing yields

$$
19R-L\le100\Delta. \tag{4}
$$

For the other direction put $C=1621/1000$ and let $c$ be either $C$ or $809/500$. Define

$$
\delta_t=(h_{D(t)}-ch_t)_+,\qquad E_c=\sum_t\delta_t w_t,
\qquad u_+=\max(u,0).
$$

All slots on a finite row $r$ lie strictly between $r$ and its start $p<D(r)$. The ratio between any two weights there is at most $\rho_r^2$, where $\rho_r=h_{D(r)}/h_r\le2$. The unmatched sources and unmatched destinations on that row have equal counts. Subtracting the two matched sums from the same total shows that the row's contribution to $\Delta$ is at most $(\rho_r^2-1)$ times its unmatched source weight.

Now $\rho_r^2-C^2\le4\delta_r/h_r$ since $c\le C$ and $\rho_r+C\le4$. The entire row weighs at most $m_r$ and $1/h_r^2\le2w_r$. Summing and using (2) gives

$$
\Delta\le(C^2-1)(X-B)+8E_c. \tag{5}
$$

These are [Delay](lean/Delay.lean) and [Lag](lean/Lag.lean).

## 4. Counting the edges entering one column

Let $I_q$ count incoming edges at $q$, and let $J_q$ count indices $t<q$ with $D(t)\le D(q)$. The $q+1$ distinct entries in column $q$ and these $J_q$ distinct labels all lie in $[1,D(q)]$. An entry in the intersection gives an incoming edge. Thus

$$
q+1+J_q\le D(q)+I_q.
$$

We must allow the diagonal to decrease. Write $b=1-1/c$ and let $F_q$ be the number of indices $t<q$ with

$$
ch_t<h_{D(q)}<h_{D(t)}.
$$

For fixed $t$, the middle quantities are distinct integers strictly between the endpoints. There are at most $\delta_t$ of them, and $w_q\le w_t$. Consequently $\sum_q F_qw_q\le E_c$.

Put $j=J_q+F_q$. If $j<q$, then $h_{D(q)}\le c h_j$. Otherwise all $j+1$ indices $0,\ldots,j$ would be counted in $J_q$ or $F_q$. If $j\ge q$ we can use $h_{D(q)}\le c h_j+\delta_q$. The common bound and the previous count imply

$$
h_{q-I_q}\le b h_{D(q)} + k+F_q+\delta_q.
$$

For each $q$ the $I_q$ incoming source dates are distinct. The last $I_q$ possible dates minimize their total weight. Telescoping gives the lower bound $m_{q-I_q}-m_q$. For $z=b h_{D(q)}$ and $u=k+F_q+\delta_q$, we have

$$
m_{q-I_q}\ge\frac1{z+u}\ge\frac1z-\frac{u}{z^2}
\ge\frac{m_{D(q)}}{b}-7u w_q.
$$

The last step uses $7b^2\ge1$ and $h_{D(q)}\ge h_q+1$. Summing with $k\sum w_q\le1$ gives

$$
B\ge X/b-L-7-14 E_c. \tag{6}
$$

See [Ranks](lean/Ranks.lean) and [Pressure](lean/Pressure.lean).

## 5. Turning the weight change into crossings

Set $a=2-c$ and $Z_a=\sum_q (A(q)-a q)_+ w_q$. The basic size estimates imply

$$
\begin{aligned}
(c-1)L-Z_a-2 &\le X,\\
L-cX &\le E_c\le 2(L-cX)+2Z_a+2. \tag{7}
\end{aligned}
$$

For the first inequality use (2), $q-A(q)\ge (1-a)q-(A(q)-a q)_+$ and $q w_q=m_q-(k+1) w_q$. For the second, write

$$
m_q-cm_{D(q)}=\frac{h_{D(q)}-c h_q}{h_q h_{D(q)}}.
$$

The reciprocal of the denominator lies in $[w_q/2,w_q]$ by (1). The negative part of the numerator is at most $(A(q)-a q)_+ + k$ by (1). This proves (7) after summation. See [Sandwich](lean/Sandwich.lean) and [Excess](lean/Excess.lean).

Combining (3)–(6), with $G=C^2-1$, gives a single linear inequality

$$
(19/100+G)(X/b-L-7-14E_c)
\le GX+(21/200)L+8E_c. \tag{8}
$$

Here are the two substitutions. They use only rational arithmetic and $L\ge0$.

* For $c=C$ and $b=621/1621$, substitute $X\ge(L-E_c)/c$ in (8). This gives $E_C\ge L/165000-1/2$.
* For $c=809/500$ and $b=309/809$, take $a=191/500$. Replace $E_c$ by the upper bound from (7) in (8), then use $X\ge(c-1)L-Z_a-2$. This gives $Z_a\ge L/25000-2$.

The exact comparisons are checked in [MassBounds.lean](lean/MassBounds.lean).

## 6. Why a positive fraction follows

Let $H_k(S)=\sum_{q<N,\ q\in S}m_q$. For $k\ge\max(1,K)$, a nonzero diagonal excess at $C$ implies $q\in U_K$ since $1000D(q)>1621q+621k$. By (1), $\delta_q\le0.379h_q$. Thus $E_C\le0.379H_k(U_K)$.

At $a=0.382$, the excess in $A(q)$ is at most $0.118 q$ by (1). Outside $V_K$ it is at most $k/500$. Hence $Z_a\le0.118H_k(V_K)+1/500$. Substituting in the two estimates gives

$$
L\le62535 H_k(U_K)+82500,\qquad
L\le2950 H_k(V_K)+50050. \tag{9}
$$

For fixed $k$, the difference between the shifted and ordinary harmonic sums over any set of positive indices is bounded uniformly in $N$, by comparison to the difference over all positive indices. Dividing by $\log N$ gives the claimed lower logarithmic densities.

For the ordinary counting result fix $N$, set $T=2^{300000}$ and take $k=\lfloor N/T\rfloor$. The case $k=0$ is immediate. Otherwise $k\ge K$ when $N\ge KT$. Each block $2^ik\le q+k<2^{i+1}k$ contributes at least $1/2$ to $L$. We have $300000$ such blocks, so $L\ge150000$. Each sum on the right of (9) is therefore at least one. Each summand is at most $1/k$, so each set has at least $k$ members below $N$. This proves the result.

[Hits.lean](lean/Hits.lean) proves (9). [Main.lean](lean/Main.lean) proves the counting statement and states the two unbounded-excess results in terms of the game. The lower natural density bound is deliberately small. Its purpose is to rule out zero density.
