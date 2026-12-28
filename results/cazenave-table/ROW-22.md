# Paying for the edges of a shortest path

[Result](README.md) · [Prior work](README.md#prior-work)

**The main theorem has a Lean proof.** Let $`G`$ be a finite simple connected graph of order $`n\ge2`$, with diameter $`D`$, maximum degree $`\Delta`$, largest adjacency eigenvalue $`\rho`$, and Randić index $`R=\sum_{uv\in E}(d_ud_v)^{-1/2}`$ over unordered edges. Then

```math
2R>D+\log\Delta\ \ge\ D+\log\rho.                 \tag{1}
```

The logarithm is natural. The last comparison follows from the maximum row sum. This addresses [Cazenave, Table 1, row 22](https://arxiv.org/pdf/2611.03879v2#page=3), corpus #1997315. [Yang and Lu](https://arxiv.org/abs/1104.0426) establish the constant gap $`2R-D\ge2\sqrt2-2`$ for connected graphs on at least three vertices. We give an argument with an additional term that grows with the number of vertices off the path. [Ke’s earlier proof](README.md#prior-work) also charges the losses to edges leaving the path.

Here is the stronger estimate we will use. If $`P=p_0\ldots p_D`$ is a shortest path of length $`D\ge3`$, and $`b=n-D-1`$, then

```math
2R\ \ge\ D+2\sqrt2-2+\frac{3b}{5\sqrt\Delta}.           \tag{2}
```

The proof of (2) also works for a shorter geodesic with $`D`$ replaced by its length. To use it for (1), take a diameter path.

## 1. Separate the loss on the path from the gains outside it

The path is induced. Write $`e_i=d_P(p_i)`$, $`x_i=d_G(p_i)`$, $`s_i=x_i-e_i`$, and
$`w_i=\sum_{p_j\sim_P p_i}1/\sqrt{e_i e_j}`$.
At the endpoints $`w_i=1/\sqrt2`$. At the two indices $`1,D-1`$ it is $`(1+\sqrt2)/2`$, and elsewhere it is 1. In particular $`2R(P)=D+2\sqrt2-2`$.

Put $`q_i=\sqrt{e_i/x_i}`$. The factor lost on a path edge is $`1-q_iq_j\le (1-q_i)+(1-q_j)`$. Hence the total loss in **twice** the index, relative to the path on its own, is at most

```math
2\sum_i w_i(1-q_i)=\sum_i s_i\ell_i,\qquad
  \ell_i=\frac{2w_i}{\sqrt{x_i}(\sqrt{x_i}+\sqrt{e_i})}.
```

Charge $`\ell_i`$ to each of the $`s_i`$ edges leaving the path at $`p_i`$.

Let $`S=V(G)\setminus V(P)`$. For $`v\in S`$ write $`d=d_v`$, let $`p`$ count its neighbors on the path, and set
$`M_v=\max_{u\in N[v]}d_u,\ m_v=\sqrt{M_v}`$.
The closed neighborhood includes $`v`$. We have $`p\le3`$, since two neighbors with indices differing by more than two would give a shortcut.

Give $`v`$ the full contribution $`2/\sqrt{d x_i}`$ from each edge to the path, less its charge $`\ell_i`$, and half the contribution from each edge to another vertex of $`S`$. The latter sum is at least $`(d-p)/(\sqrt d\,m_v)`$. Reserve $`1/m_v`$ from the resulting budget. For $`p=0`$ the contributions already suffice. For $`p>0`$ divide the remaining internal-edge allowance, possibly negative, equally over the $`p`$ path neighbors.

For one such incidence $`v\sim p_i`$, put $`z=m_v/\sqrt{x_i}\ge1`$. Before subtracting $`\ell_i`$, the amount left on that edge is at least

```math
\frac{2}{\sqrt{d x_i}}+\frac{(d-p)/\sqrt d-1}{p m_v}
 =\frac{\sqrt d+p(2z-1)/\sqrt d-1}{p m_v}
 \ \ge\ \frac{2\sqrt{p(2z-1)}-1}{p m_v}
 \ \ge\ \frac{g(z)}{m_v},\quad g(z)=\frac{2\sqrt{6z-3}-1}{3}.
```

Use AM–GM, then observe that the derivative of $`(2\sqrt{p(2z-1)}-1)/p`$ in $`p`$ has the sign of $`1-\sqrt{p(2z-1)}\le0`$.

## 2. Bound the unpaid charge at one incidence

Put $`c_i=1/72`$ at the two indices $`1,D-1`$ and $`c_i=1/120`$ elsewhere. We claim

```math
\ell_i-\frac{g(z)}{m_v}\ \le\
      \frac{c_i(M_v-2)}{m_v(x_i-e_i)} .                          \tag{3}
```

Abbreviate $`m=m_v,\ M=m^2,\ x=x_i,\ e=e_i,\ w=w_i`$. A cross edge implies $`x\ge e+1`$ and $`M\ge x\ge2`$.

For $`1\le z\le2`$, $`m\ell_i/z=2w/(\sqrt x+\sqrt e)\le4/5`$. The possible upper bounds are $`\sqrt2/(\sqrt2+1)`$ and $`(1+\sqrt2)/(\sqrt3+\sqrt2)`$. The concave function $`g`$ is above $`4z/5`$ at both endpoints and hence throughout. This proves (3) here.

For $`z\ge2`$ put $`u=\sqrt{e/x}`$ and $`B=1/c_i`$. Take $`a=12/7`$ at the two special indices and $`10/7`$ elsewhere. Then $`a\ge2w/\sqrt e`$, so

```math
m\ell_i \le az\frac{u}{1+u},\qquad
     \frac{M-2}{x}=z^2-\frac2x\ge z^2-1.
```

Thus it suffices to bound

```math
(1-u^2)\left(az\frac{u}{1+u}-g\right)
   =az u-(az-g)u^2-g
   \ \le\ (z^2-1)/B .
```

If $`az\le2g`$, the expression on the left is nonpositive since $`0\le u\le1`$. Otherwise its maximum over all real $`u`$ is $`(az-2g)^2/[4(az-g)]`$.

Write $`h=\sqrt{6z-3}\ge3`$, so $`z=(h^2+3)/6`$ and $`g=(2h-1)/3`$. For $`a=10/7`$, the condition $`az>2g`$ implies $`h>4`$, since $`10h^2-56h+58\le0`$ on $`[3,4]`$ by convexity. It remains to prove positivity of

```math
P(h)=1323\left[4(az-g)(z^2-1)-B(az-2g)^2\right].
```

The following coefficients in **descending powers** of $`y`$ give a short certificate. The first transformation covers $`[t,6)`$ by $`y\ge0`$. The second covers $`[6,\infty)`$.

| $`(a,B,t)`$ | Polynomial | Coefficients |
|---|---|---|
| $`10/7,120,4`$ | $`(1+y)^6 P((4+6y)/(1+y))`$ | 621450, 3115368, 6337086, 6552720, 3584758, 974376, 101410 |
| | $`P(6+y)`$ | 35, 1162, 7324, 8868, 20499, 306666, 621450 |
| $`12/7,72,3`$ | $`(1+y)^6 P((3+6y)/(1+y))`$ | 249615, 1164888, 2627667, 2726244, 1321056, 303696, 27108 |
| | $`P(6+y)`$ | 42, 1414, 12391, 41772, 60828, 110934, 249615 |

All are positive. This finishes the scalar estimate.

## 3. Sum locally before using the maximum degree

Let $`a_j`$ count vertices of $`S`$ at distance $`j`$ from $`p_0`$, with missing levels given count zero. Every edge stays in one level or joins consecutive levels. Each level contains at most one path vertex. A vertex at level $`j`$ therefore has degree at most $`2+\sum_{|k-j|\le1} a_k`$, subtracting the vertex itself from the count of possible neighbors.

For $`v`$ at level $`j`$,

```math
m_v\le L_j=\sqrt{2+\sum_{|k-j|\le2}a_k}.
```

If $`v\sim p_i`$ we also have $`M_v\le2+A_i`$, where $`A_i=\sum_{|k-i|\le3}a_k`$. Since $`(t-2)/\sqrt t`$ is increasing for $`t>0`$, the sum of the right sides in (3) at a fixed $`p_i`$ is at most

```math
c_i A_i/\sqrt{2+A_i}\ \le\ c_i\sqrt{A_i}
    \ \le\ c_i\sum_{|k-i|\le3}\sqrt{a_k}.
```

Indeed, the $`s_i=x_i-e_i`$ incidences cancel the denominator, and when $`s_i=0`$ the sum is empty. Each level appears at most seven times, including at most two special indices. Its total coefficient is bounded by $`5/120+2/72=5/72`$.

Put $`T=\sum_{v\in S}1/m_v`$, $`U=\sum_j\sqrt{a_j}`$. The reserve and the charge estimate give

```math
2R-2R(P)\ge T-\frac5{72}U .
```

Cauchy–Schwarz gives

```math
U^2\le\left(\sum_{a_j>0}a_j/L_j\right)
           \left(\sum_{a_j>0}L_j\right)
      \le T(4+\sqrt3)U.
```

For the last inequality, whenever $`a_j\ge1`$ we have $`L_j\le\sqrt{3a_j}+\sum_{0<|k-j|\le2}\sqrt{a_k}`$. Each term in the latter sum occurs for at most four centers. Consequently $`U\le(4+\sqrt3)T`$, also when $`U=0`$. Since $`\sqrt3<44/25`$, the increase is at least $`3T/5`$, which is at least $`3b/(5\sqrt\Delta)`$. This proves (2).

## 4. Obtain the logarithm

A path vertex has at most two path neighbors. An outside vertex sees at most three path vertices and at most $`b-1`$ others. Thus $`b\ge\Delta-2`$. With $`t=\sqrt\Delta\ge\sqrt2`$, it remains to show

```math
2\sqrt2-2+\frac35(t-2/t)-2\log t>0.
```

The derivative has the sign of $`3t^2-10t+6`$, so the minimum on this ray is at $`t_*=(5+\sqrt7)/3`$. Squaring gives $`2.548<t_*<2.55`$. We have $`\log(2.55)<0.937`$ by summing the exponential series at $`0.937`$ through degree eight. Therefore the minimum exceeds
$`0.828+0.6(2.548-2/2.548)-1.874=18859/1592500>0`$.
All decimals here are rational numbers.

For $`D=1`$ the graph is complete and $`2R=n>1+\log(n-1)`$. For $`D=2`$, put $`m=|E|`$. The row sum of $`A^2`$ at $`v`$ is at most $`2m-(n-1)`$, since $`v`$ and its nonneighbors have total degree at least $`d_v+(n-1-d_v)`$. Thus $`\rho^2\le2m-(n-1)`$. For the vector $`(\sqrt{d_v})_v`$, Rayleigh gives $`\sum_{uv\in E}\sqrt{d_ud_v}\le m\rho`$. Cauchy–Schwarz yields $`m\le R\rho`$. Hence $`2R\ge\rho+(n-1)/\rho\ge2\sqrt{n-1}\ge2\sqrt\Delta>2+\log\Delta`$, using $`\sqrt\Delta>1`$. This finishes (1).

[Back to the result](README.md)
