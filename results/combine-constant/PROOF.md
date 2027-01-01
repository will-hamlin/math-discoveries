# The shortest game and the largest error

Use $a_0=a_1=1$, $p_0=p_1=0$ and, for $i\ge1$,

$$
a_{i+1}=i a_i+a_{i-1},\qquad
p_{i+1}=i p_i+p_{i-1}+1.
$$

For the canonical expansion $N=\sum_{i=1}^r d_i a_i$, one has $0\le d_i\le i$, and $d_i=i$ forces $d_{i-1}=0$ when $i\ge2$. Bołdyriew et al. show that the shortest game takes $M(N)=\sum_i d_i p_i$ turns. Indeed a combine increases the sum of the $p$ weights by one. A split at $i$ has change vector equal to combine $i$ minus combine $i-1$, so has zero price. A combine-only play from units exists by building the desired coins separately up their recurrence trees.

## 1. A certificate from two consecutive terms

Put $D_i=a_i p_{i+1}-p_i a_{i+1}$. Then $D_0=0$ and $D_i=a_i-D_{i-1}$ for $i\ge1$. Thus $0<D_i\le a_i$ for $i\ge1$, using strict growth from $a_1$ onward. In particular the ratios strictly increase.

For $i\ge1$ and $j\ge i$ we claim

$$
0\le a_i p_j-p_i a_j,\qquad
i(a_i p_j-p_i a_j)+a_i\le a_j. \tag{1}
$$

For the second inequality let $F_j=a_j-i(a_i p_j-p_i a_j)$. We have $F_i=a_i$ and $F_{i+1}=a_{i+1}-iD_i$. For $1\le i\le4$ direct calculation gives $F_{i+1}-a_i=0,1,0,4$, respectively. For $i\ge5$ this difference is

$$
2a_{i-1}-a_{i-2}-iD_{i-2}
\ge (i-5)a_{i-2}+2a_{i-3}>0.
$$

Now $F_{j+1}=jF_j+F_{j-1}-i a_i$ for $j\ge i+1$. The two base bounds propagate, proving (1).

Consequently $p_i/a_i$ has a finite limit $\alpha$, with

$$
\frac{p_i}{a_i}<\alpha\le\frac{p_i}{a_i}+\frac1{i a_i}.
\tag{2}
$$

Either endpoint is computable using only integers. For example $a_{10}=1257686$ and $p_{10}=830199$ already certify the first six places.

## 2. Evaluating the constant

For $i\ge0$ set

$$
b_i=\sum_{k=0}^\infty \frac1{k!(k+i)!}=I_i(2).
$$

The series can serve as the definition here. Splitting $k+i$ into two terms in the numerator of $b_{i-1}$ gives $b_{i-1}=i b_i+b_{i+1}$ for $i\ge1$. Therefore the same linear expression telescopes for both recurrences,

$$
 b_n a_{n+1}+b_{n+1}a_n=b_0+b_1,\qquad
 b_n p_{n+1}+b_{n+1}p_n=\sum_{i=1}^n b_i.
$$

Their quotient is a convex combination of two successive ratios, so it tends to $\alpha$. Group the absolutely convergent product $e\cdot e=\sum_{r,s\ge0}1/(r!s!)$ by $|r-s|$. This gives $e^2=b_0+2\sum_{i\ge1}b_i$ and hence

$$
\boxed{\displaystyle \alpha=\frac{e^2-I_0(2)}{2(I_0(2)+I_1(2))}}.
$$

## 3. The unique worst starting number

Write $e_i=\alpha a_i-p_i$. For $i\ge1$ equation (2) gives $0<e_i\le 1/i$. Also $e_0=e_1=\alpha$ and

$$
i e_i=1+e_{i+1}-e_{i-1}.
\tag{3}
$$

The error $\alpha N-M(N)$ is exactly $\sum_i d_i e_i$, so lies in $[0,r]$ for $N<a_{r+1}$. This gives $M(N)/N\to\alpha$ as well since $a_r\ge(r-1)!$.

For each $r\ge1$ the unique largest error on $0\le N<a_{r+1}$ occurs at

$$
N_r=1+\sum_{i=2}^r(i-1)a_i
=a_{r+1}-1-\sum_{i=1}^{r-1}a_i.
$$

To see this let $m_1=1$ and $m_i=i-1$ for $i\ge2$. The digits $m_i$ are legal. We show that saturating any higher position costs more than the gain,

$$
e_i<m_{i-1}e_{i-1}\qquad(i\ge2).
$$

For $i=2$ this follows from $\alpha<1$, and for $i=3$ from $\alpha<2/3$ by (2) at index 4. For $i\ge4$, equation (3) gives

$$
(i-2)e_{i-1}\ge\frac{i-3}{i-1}>\frac1i\ge e_i.
$$

Induct on the length of a prefix. The one-digit maximum is immediate. If the top digit is at most $m_r$, the induction bound on the shorter prefix gives the result, with equality only at the claimed digits. If it equals $r$, the previous digit must vanish. Even optimizing the remaining $r-2$ positions cannot recover the loss just proved. The expression for $N_r$ follows by summing $i a_i=a_{i+1}-a_{i-1}$.

Finally the maximum itself has an exact telescoping form and a second-order asymptotic,

$$
\begin{aligned}
\alpha N_r-M(N_r)
 &=r+e_{r+1}-e_0-\sum_{i=1}^{r-1}e_i \\
 &=r-\log r+C+O(1/r),\\
C&=-\alpha-\gamma+\sum_{i=1}^\infty(1/i-e_i).
\end{aligned}
$$

The first line sums (3). Since $e_i\le1/i$, equation (3) also gives $e_i=1/i+O(i^{-2})$, proving convergence and the claimed remainder by the harmonic sum estimate. Here $\gamma$ is Euler's constant.

## What is checked

The Lean files prove the finite inequalities, a Cauchy modulus, the six-place enclosure for every $j\ge10$, the adjoint identity for integer weights, and the exact unique maximizing word with $\alpha$ replaced by any $p_j/a_j$ for $j>r$. The finite maximality proof works with the integer numerator $a_i p_j-p_i a_j$ throughout. Sections 2 and 3 give the real-series evaluation, strict comparison at the limit and asymptotic analysis in writing. The price interpretation is the original paper's result.
