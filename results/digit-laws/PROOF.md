# A matching model, a joint local limit and the law of every gap

Set $a_0=a_1=1$, $a_{i+1}=i a_i+a_{i-1}$, and $A_i=a_{i+1}-a_i$. Choose an integer uniformly in $[a_n,a_{n+1})$. By the canonical expansion theorem of Bołdyriew et al. this is uniform on the words

$$
0\le d_i\le i,\qquad d_n>0,\qquad
d_i=i\ \Longrightarrow\ d_{i-1}=0\quad(i\ge2).
$$

Use $S=\sum_i d_i$ for the number of summands, $Z$ for the number of zero digits, and $G_k$ for the number of gaps of size $k$ between successive summands, counting repetitions. We prove the Gaussian conjecture in the paper, a two-dimensional local strengthening, exact finite counts for gaps, and limiting laws for all gap sizes. All asymptotics below take $n\to\infty$.

## 1. Weighted matchings give exactly the uniform law

Take $n\ge2$. Match positions $i-1,i$ precisely when $d_i=i$ for $i\ge2$. The pairs are disjoint and have forced word $(0,i)$. Every remaining position is free with the following alphabet.

| Position | Choices | Size $w_i$ |
|---|---|---|
| 1 | $0,1$ | 2 |
| $2\le i<n$ | $0,\ldots,i-1$ | $i$ |
| $n$ | $1,\ldots,n-1$ | $n-1$ |

Conversely every such filling is legal and returns its own matching. Give the edge ending at $i$ weight $\lambda_i=1/(w_{i-1}w_i)$. A matching $M$ has probability proportional to $\prod_{i\in M}\lambda_i$, indexing edges by their upper end. Independently draw all the free-alphabet uniforms $Y_i$ and overwrite the matched pairs. Each word has the same probability, since the number of fillings is $\prod_i w_i$ times the matching weight.

Deleting any prescribed edges from a matching yields an injection. Thus the probability that $M$ contains any given set of edges is at most the product of their weights. In particular $\lambda_i=O(i^{-2})$ uniformly, and with an absolute $C$,

$$
\Pr(|M|\ge m)\le \frac{C^m}{m!}.
\tag{1}
$$

This is the sum bound over sets of $m$ edges. It gives uniform bounds on all fixed moments of $|M|$.

A second description gives exact joint counts. Let $P_n$ be the sum of $u^S z^Z$ over all legal words of length $n$, allowing a zero top. Then $P_0=1$, $P_1=z+u$, and

$$
P_i=(z+u+\cdots+u^{i-1})P_{i-1}+zu^iP_{i-2}\quad(i\ge2).
$$

The required polynomial is $P_n-zP_{n-1}$. These identities follow by looking at the last tile. [Matching.lean](lean/Matching.lean) proves the corresponding identity for arbitrary integer digit weights, directly from greedy division.

## 2. Centering and fluctuations

Write $Y=\sum_iY_i$, $U=\sum_i 1_{\{Y_i=0\}}$ and

$$
\mu_n=\frac{n(n-1)}4+1,\quad
V_n=\sum_{i=1}^n\frac{w_i^2-1}{12},\quad
\sigma_n=\frac{n^{3/2}}6,\quad \tau_n=\sqrt{\log n}.
$$

Direct summation gives $\mathbb E Y=\mu_n$, $\operatorname{Var}Y=V_n\sim \sigma_n^2$, $\mathbb E U=H_{n-1}-1/2$, $\operatorname{Var}U=\log n+O(1)$. Here $H_k$ denotes the $k$th harmonic number.

The corrections obey

$$ \mathbb E|S-Y|=O(\log n),\qquad |Z-U|\le 2|M|. $$

The first follows by summing $O(i)\lambda_i$. More precisely,

$$
\begin{aligned}
\mathbb E S&=\mu_n+O(1),&
\operatorname{Var}S&=V_n-n/6+O(1),\\
\mathbb E Z&=\log n+O(1),&
\operatorname{Var}Z&=\log n+O(1).
\end{aligned}
\tag{2}
$$

Conditional on $M$, each pair replaces two independent uniforms by constants. The conditional mean of either sum changes by $O(1)$ per pair, since $i-\mathbb E(Y_{i-1}+Y_i)$ is bounded. The variance of the conditional mean is $O(1)$ by (1). The conditional variance of $Z$ loses at most $2|M|$ compared with $U$. For $S$, an interior edge with $3\le i<n$ removes variance $(2i^2-2i-1)/12$. Its inclusion probability is $\lambda_i(1+O(i^{-2}))$, since it equals $\lambda_i$ times the probability that neither endpoint is matched, by inserting the edge. The latter probability differs from one by at most the sum of the three incident weights. Since $\lambda_i=1/(i(i-1))$ here, the mean variance removed is $1/6+O(i^{-2})$ per interior edge. The two boundary edges contribute $O(1)$ in total. This proves (2).

## 3. A joint local Gaussian theorem

Put $\phi(x)=e^{-x^2/2}/\sqrt{2\pi}$. Uniformly for integers $s,z$,

$$
\sigma_n\tau_n\,\Pr(S=s,Z=z)
=\phi\left(\frac{s-\mu_n}{\sigma_n}\right)
 \phi\left(\frac{z-\log n}{\tau_n}\right)+o(1).
\tag{3}
$$

Each marginal also satisfies its own uniform local limit, with the other scale and density removed.

**Weak convergence.** For the independent baseline, $\operatorname{Cov}(Y,U)=O(n)$ because each coordinate contributes a bounded amount. After division by $\sigma_n\tau_n$ this tends to zero. In any fixed linear combination of the two standardized sums the largest absolute centered summand is $O(n^{-1/2}+(\log n)^{-1/2})$. The sum of the variances tends to the squared Euclidean norm of the two coefficients. The triangular-array central limit theorem therefore gives two independent standard normals. Equivalently, in the characteristic function expansion the sum of the absolute third moments is bounded by the largest summand bound times the total variance and tends to zero. The corrections in §2 vanish in probability on the stated scales, so the same limit holds for $S,Z$.

**Uniform control near zero.** Condition on any matching with $|M|\le n^{1/4}$. For an unmatched interior $i\ge3$ consider $X=tY_i+v1_{\{Y_i=0\}}$, where $|t|\le 1/n$ and $|v|\le\pi$. Two independent copies differ by at most $1+\pi<2\pi$. Thus

$$
1-|\mathbb E e^{\mathrm i X}|^2
=\mathbb E[1-\cos(X-X')]\ge c\operatorname{Var}X
\ge c'(i^2t^2+v^2/i).
$$

The first bound uses the positive minimum of $(1-\cos x)/x^2$ with the continuous value at zero on that compact interval. For the second, the squared correlation between $Y_i$ and its zero indicator is $3/(i+1)\le3/4$. At most $2n^{1/4}$ positions were removed. The remaining sum of squares is at least a constant times $n^3$, and the remaining reciprocal sum at least a constant times $\log n$ even if the smallest indices were removed. Multiplication bounds the conditional characteristic function in absolute value by

$$ \exp[-c''(n^3t^2+(\log n)v^2)]. $$

**Away from zero.** For $1/n\le |t|\le\pi$ and $n/2\le i<n$, a free interior factor has absolute value bounded by

$$
\left|\frac{\sin(it/2)}{i\sin(t/2)}\right|+\frac2i .
$$

Here $i$ in the fraction is the integer index. For $|t|\ge 8\pi/n$ the fraction is at most $2\pi/(n|t|)\le1/4$. Below that threshold $i|t|/2$ lies in $[1/4,4\pi]$. The supremum of $|\sin x|/x$ there is strictly below one and the extra factor $(|t|/2)/\sin(|t|/2)$ tends uniformly to one. Thus each such factor is bounded by a fixed $q<1$ for large $n$. At least $n/3$ of these factors remain.

**Inversion.** The excluded matchings have probability $o(1/(\sigma_n\tau_n))$ by (1), so their contribution vanishes even after scaling the full Fourier integral. The outer region contributes $O(\sigma_n\tau_n q^{n/3})$. In the inner region substitute $(t,v)=(x/\sigma_n,y/\tau_n)$. The centered transform, restricted to the retained matchings, converges pointwise to $\exp(-(x^2+y^2)/2)$ and is dominated by an integrable Gaussian. Extending by zero off the scaled region gives convergence in $L^1$. The inversion error is bounded by that norm independently of the lattice point. This proves (3). For either marginal set the other frequency equal to zero and use the same one-dimensional inversion.

## 4. Exact counts for any gap size

Set $R_n=1$, $R_{n+1}=-1$, and for $j=n-1,\ldots,0$ let

$$ R_j=(j+1)R_{j+1}+R_{j+2}. $$

We suppress the dependence on $n$. For $1\le j\le n$, $R_j$ counts legal continuations after a positive digit at $j$ with a positive top digit. There is one empty continuation at $n$ and $n-1$ choices at $n-1$. Earlier, there are $j+1$ ordinary choices at $j+1$ and an extra possibility of saturating $j+2$ if the preceding digit was zero. After a zero at $j$ there are $R_j+R_{j+1}$ continuations, also valid at $j=n$ by the boundary convention. Consequently

$$
 A_n=a_{j+1}R_j+a_jR_{j+1},\qquad
 \Pr(d_j=0)=a_j(R_j+R_{j+1})/A_n.
\tag{4}
$$

For $1\le i<j\le n$ the exact number of words with a positive gap from $i$ to $j$ is

$$ A_i\bigl(j-1_{\{j=i+1\}}\bigr)R_j. \tag{5} $$

There are $A_i$ prefixes ending in a positive digit. All intermediate digits are zero. At $j$ saturation is allowed precisely when there was an intermediate zero. This proves (5). Sum over $j-i=k$ and divide by $A_n$ for $\mathbb E G_k$. Also $G_0=S-n+Z$ because each occupied position starts one new group of equal summands.

Here is the exact finite answer for the whole tail from $K\ge2$. A positive digit starts a gap of at least $K$ exactly when the next $K-1$ positions are zero and there is room for them. The positive top guarantees the next occupied position. Thus

$$
T_K(n)=\mathbb E\sum_{k\ge K}G_k
=\frac1{A_n}\sum_{i=1}^{n-K+1} A_i(R_{i+K-1}+R_{i+K}).
\tag{6}
$$

In particular the term ending in a forced zero at the top contributes zero.

## 5. Exactly one third

For $n\ge2$ the finite formula simplifies to

$$
3A_nT_3(n)=A_n-3a_n+(n+2)a_{n-2}-a_{n-1}.
\tag{7}
$$

To check it, put

$$
V_i=3(a_{i+1}R_{i+1}+a_iR_{i+2})
-(a_{i+1}R_{i+3}+a_iR_{i+4})
-3a_{i+1}(R_{i+2}+R_{i+3}),
$$

extending $R_{n+2}=n+2$ by the same recurrence. Substitution gives $V_0=A_n$ and $V_{i-1}-V_i=3A_i(R_{i+2}+R_{i+3})$ for $1\le i\le n-2$. Finally $V_{n-2}=3a_n-(n+2)a_{n-2}+a_{n-1}$. This proves (7) by telescoping. The remainder lies in $(0,3a_n]$ by the recurrence. Hence

$$ 0<\frac13-T_3(n)\le\frac1{n-1}. $$

[Third.lean](lean/Third.lean) checks the forced-zero count, telescoping identity and the inequality after clearing denominators.

## 6. The limiting law of the long gaps

Put $b_j=\sum_{\ell\ge0}1/(\ell!(\ell+j)!)=I_j(2)$ and $D=b_0+b_1$. Then $b_j=(j+1)b_{j+1}+b_{j+2}$ and $a_{j+1}b_j+a_j b_{j+1}=D$, as in the [shortest-game proof](../combine-constant/PROOF.md). Equation (4) and the alternating determinant of the two backward recurrences give

$$
 D R_j-A_n b_j=(-1)^{n-j}a_j(b_n+b_{n+1}).
$$

In fact $R_j b_{j+1}-R_{j+1} b_j$ changes sign each step and equals $b_n+b_{n+1}$ at the top. In particular $R_j/A_n\to b_j/D$ for fixed $j$.

For $K\ge3$, passage to the limit in (6) is justified by a summable majorant. We have $a_{j+1}\ge j!$ and $a_{i+1}\le 2e\,i!$, the latter by multiplying the inequalities $a_{i+1}/(i a_i)\le1+1/(i(i-1))$ for $i\ge2$. Also $R_j/A_n\le 2/a_{j+1}$ by (4) and $A_n\ge a_{n+1}/2$ at $j=n\ge2$. Thus each summand is bounded by a constant times $i!/(i+K-1)!$.

For $h\ge1$ let $F_h=\sum_{i\ge1}a_i b_{i+h}$. The identity

$$
h a_i b_{i+h}=
(a_i b_{i+h-1}+a_{i-1}b_{i+h})
-(a_{i+1}b_{i+h}+a_i b_{i+h+1})
$$

gives $F_h=(b_h+b_{h+1})/h$ since the last boundary tends to zero by the factorial bounds and $b_j\le e/j!$. Expanding $A_i=a_{i+1}-a_i$ in (6) yields

$$
\begin{aligned}
D\,T_K&=F_{K-2}-F_K-b_{K-1}-b_K,\\
T_K:=\lim_n T_K(n)
&=\frac{(K^2+2K+2)b_K+(K+2)b_{K+1}}{K(K-2)D}.
\end{aligned}
\tag{8}
$$

In particular, $\mathbb E G_k\to T_k-T_{k+1}$ for $k\ge3$. The tail satisfies $T_K\sim 1/(D K!)$ since $K!b_K\to1$ by its series.

**Joint count distribution.** There is also a direct probability model for the limiting random vector $(G_3,G_4,\ldots)$. On the infinite path use the same matching law with $w_1=2$, $w_i=i$ for all $i\ge2$, and no positive-top condition. Normalize over all finite matchings and draw the free digits as in §1. The normalizing sum is finite since it is at most $\exp(\sum_i\lambda_i)$. Count the long gaps in this infinite sequence.

Indeed the probability of any edge ending at or above $n$ in the infinite model is $O(1/n)$ by the deletion bound. Conditional on no such edge, the matching below $n$ has exactly the finite law conditional on no edge ending at $n$. The latter event fails with probability $O(n^{-2})$. The free alphabets below $n$ coincide. Hence the digit laws on each fixed initial segment converge in total variation. Positive digits occur infinitely often almost surely since the matching is finite and the remaining draws are independent. The majorant for (6) with $K=3$ shows that the probability of any long gap starting after $m$ is $O(1/m)$ uniformly, also in the infinite model by finite-segment convergence. Gaps beginning among the first $m$ positions and ending after a cutoff $L>m$ have length at least $L-m$, with probability tending uniformly to zero by the same factorial majorant. Truncating and then taking limits proves convergence of the **whole long-gap vector in total variation**.

The limiting maximum gap has tail asymptotic $1/(D K!)$ too. The upper bound is $T_K$. For the lower bound, use just the event that a gap of size at least $K$ begins at position 1. Its limiting probability is $(b_K+b_{K+1})/D$ by (6), with the same leading term.

## 7. Short gaps and sampling conventions

Let $B$ be the number of adjacent pairs of zero digits. We have $\mathbb E B=O(1)$ since the free probability at $i,i+1$ is $O(i^{-2})$ and the probability that either digit is overwritten is also $O(i^{-2})$. Counting adjacent occupied pairs and isolated zeros gives

$$
G_1=n-1-2Z+1_{\{d_1=0\}}+B,\qquad
0\le Z-G_2\le 1_{\{d_1=0\}}+2B.
$$

Hence $\mathbb E G_1=n-2\log n+O(1)$ and $\mathbb E G_2=\log n+O(1)$. The pair

$$ \left(\frac{G_1-n+2\log n}{2\sqrt{\log n}},\,
\frac{G_2-\log n}{\sqrt{\log n}}\right) $$

converges to $(-W,W)$ for a standard normal $W$, independent of the limiting standardized summand count by §3. These statements concern counts in one uniformly sampled expansion.

For the paper's pooled gaps, divide each expected count by $\mathbb E S-1$. Thus the positive fraction is $4/n+O((\log n)/n^2)$. Conditional on a positive gap the denominator is instead $n-1-\mathbb E Z$. Size one has probability $1-(\log n+O(1))/n$, size two has probability $(\log n+O(1))/n$, and each fixed $k\ge3$ has probability $(T_k-T_{k+1}+o(1))/n$. For finite $n$ the exact pooled law follows from (4), (5) and the polynomial in §1. This distinguishes a pooled gap from the counts on one integer.
