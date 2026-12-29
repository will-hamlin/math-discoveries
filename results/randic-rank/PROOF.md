# Proof

[Result](README.md) · [Source and prior work](SOURCES.md) · [Python check](verify.py)

Let $`A,D,L=D-A`$ be the adjacency, degree and Laplacian matrices of a connected simple graph on at least two vertices. Write $`q=\operatorname{rank} A`$, $`\rho=\lambda_{\max}(A)`$, $`\mu=\lambda_{\max}(L)`$, and $`R=\sum_{uv\in E}(d_ud_v)^{-1/2}`$. For each integer $`q\ge2`$,

```math
\sup_{\operatorname{rank} A=q}\frac{R}{\mu}=\frac{\lfloor q/2\rfloor}{2},
\qquad
\sup_{\operatorname{rank} A=q}\frac{R}{\rho}=\lfloor q/2\rfloor. \tag{1}
```

The first supremum is attained only for $`q=2,3`$, by balanced complete bipartite and balanced complete tripartite graphs, respectively. The second is attained exactly by complete bipartite graphs. Consequently $`R-\mu\le0`$ for $`q\le5`$, while $`R-\mu`$ is unbounded at **each** fixed $`q\ge6`$.

## Take a trace in the right basis

Set $`N=D^{-1/2}AD^{-1/2}`$. Its rank is $`q`$ and its trace is zero. Its eigenvalues $`\nu_i`$ lie in $`[-1,1]`$, since $`I\pm N`$ have quadratic forms $`\sum_{uv\in E}(x_u/\sqrt{d_u}\pm x_v/\sqrt{d_v})^2`$. Also

```math
2R=\operatorname{tr}(AN)=-\operatorname{tr}(LN).
```

The diagonal of $`N`$ vanishes, so the degree term drops out. In an orthonormal eigenbasis $`x_i`$ of $`N`$,

```math
2R=-\sum_i \nu_i\,x_i^{\mathsf T} L x_i
     \le \mu\sum_{\nu_i<0}|\nu_i|
     \le \mu\lfloor q/2\rfloor.
```

The last sum equals the sum of the positive eigenvalues, so it is bounded by the smaller of the two sign counts. This proof needs no common eigenbasis for $`L`$ and $`N`$.

## Which graphs attain equality?

Write $`p=\lfloor q/2\rfloor`$. The [formal statements](../../formal/Cazenave/RankEquality.lean) distinguish parts by open neighborhoods. Vertices in the same part have the same neighbors. Edges join every pair of vertices from different parts and no pair in the same part.

| Equality | All connected examples |
|---|---|
| $`R=p\mu/2`$ | Complete bipartite or tripartite graphs with all parts the same size |
| $`R=p\rho`$ | All complete bipartite graphs |
| $`R=(q+\rho)^2/8`$ | A four-cycle or a star with four leaves |

**The common step.** In the trace argument, let $`B`$ be $`-L`$ with interval $`[-\mu,0]`$ or $`A`$ with interval $`[-\rho,\rho]`$. Write the endpoints as $`l,u`$. Each term with $`\nu_i>0`$ uses the upper endpoint and each term with $`\nu_i<0`$ uses the lower one. If the final bound is attained, every one of these estimates is exact. A unit vector attaining an endpoint of the quadratic form is an eigenvector there, by expanding it in an eigenbasis of $`B`$. Thus $`(uI-B)(B-lI)N=0`$. The [matrix identities](../../formal/Cazenave/RankProduct.lean) are

```math
L(\mu I-L)N=0,\qquad A^2N=\rho^2 N,
```

each under its own equality hypothesis.

**Laplacian.** Every column of $`(\mu I-L)N`$ is constant because the graph is connected. Compare entries $`i,j`$ and $`j,j`$ in column $`j`$. Since $`N_{jj}=0`$ and all nonzero entries in that column occur at neighbors of $`j`$, this gives

```math
(\mu-d_i)N_{ij}=\sum_{k\,:\,k\not\sim i}N_{kj}.
```

The sum includes $`i`$. If $`i`$ misses $`j`$, then every vertex missed by $`i`$ also misses $`j`$, since the terms are nonnegative. Thus nonadjacency partitions the vertices into independent sets with every edge present across parts. For adjacent $`i,j`$, every term on the right now equals $`N_{ij}>0`$. There are $`n-d_i`$ terms, so $`\mu=n`$.

In any connected graph on $`n\ge2`$ vertices, $`2R\le n`$ with equality exactly when all degrees agree. Indeed $`n-2R=\sum_{ij\in E}(1/\sqrt{d_i}-1/\sqrt{d_j})^2`$. We also have $`\mu\le n`$ by bounding the sum of squared differences along edges by the sum over all vertex pairs. So $`2R=p\mu=pn`$ forces equal degrees and $`p=1`$. The [rank](../../formal/Cazenave/RankParts.lean) is the number of parts, as deleting duplicate rows and columns leaves $`J-I`$ of that size. Thus there are two or three parts, necessarily of equal size. Conversely these graphs have $`p=1`$ and $`n=2R\le\mu\le n`$.

**Adjacency.** The $`i,j`$ entry of $`A^2N`$ is positive exactly when there is a walk of three steps from $`i`$ to $`j`$. Hence every such walk has adjacent endpoints. Vertices sharing a neighbor must have identical neighborhoods, since any neighbor of the first is three steps from the second. Along any walk the neighborhoods therefore alternate between at most two possibilities. Connectedness gives exactly two, with every edge present across the two parts.

Conversely, in $`K_{a,b}`$, each edge has endpoint degree product $`ab`$. Hence $`R=\sqrt{ab}`$. The positive vector with coordinates $`\sqrt{d_i}`$ has adjacency eigenvalue $`\sqrt{ab}`$, which is the largest by the weighted row bound. As $`q=2`$, equality holds.

**Quadratic.** Equality in $`R\le p\rho\le q\rho/2\le(q+\rho)^2/8`$ also requires $`q=\rho`$. On $`K_{a,b}`$ this says $`ab=4`$, giving precisely $`K_{1,4}`$ and $`K_{2,2}`$. Both work. [Lean checks both directions of all three classifications](../../formal/Cazenave/RankAttained.lean).

## Approach the bound at every rank

Fix $`s\ge1`$. Take $`s`$ disjoint copies of $`K_{k,k}`$ with sides $`X_i,Y_i`$. Between consecutive blocks put one new vertex $`z_i`$ adjacent to all of $`X_i\cup X_{i+1}`$ and nothing else. This is the even construction. For the odd construction also add $`w`$ adjacent to $`X_1\cup Y_1`$ and to $`z_1`$ if it exists. That last edge matters for the rank.

**Rank.** The block adjacency matrix has rank $`2s`$. Each new column at an original vertex is determined by a combination of old columns. More precisely, for $`z_i`$ take the sum of the columns of representatives of $`Y_i,Y_{i+1}`$, and for $`w`$ the sum for representatives of $`X_1,Y_1`$. These match the new columns on all old rows. Subtract the indicated combinations from the new columns and perform the matching operations on the rows. The block on the new vertices becomes zero, apart from a diagonal entry $`-2`$ at $`w`$ when present. Indeed the representatives for different $`z_i`$'s have no edges between them, the two representatives for $`w`$ are joined, and their only cross-edge with the representatives for any $`z_i`$ occurs for $`z_1`$. The edge $`wz_1`$ cancels this entry. This invertible congruence proves ranks $`2s`$ and $`2s+1`$.

**Randić index.** Every original degree lies between $`k`$ and $`k+2`$. The $`sk^2`$ old edges alone give $`R\ge sk^2/(k+2)`$. In the even construction an $`X_i`$ has $`e_i`$ new neighbors and every $`Y_i`$ is unchanged. Using $`(1+x)^{-1/2}\ge1-x/2`$ and $`\sum e_i=2(s-1)`$ gives the finer bound $`R\ge sk-(s-1)`$.

**Laplacian.** The original edges contribute at most $`2k`$ times the squared norm on the old vertices by $`(x-y)^2\le2x^2+2y^2`$. For an edge from an old coordinate $`x`$ to a new one $`z`$ use

```math
(x-z)^2\le (1+\sqrt{k})x^2+(1+1/\sqrt{k})z^2 .
```

An old vertex meets at most two such edges, a new one at most $`2k`$. The possible edge between two new vertices costs at most twice the squared norm on those vertices. Thus $`\mu\le2k+2+2\sqrt{k}`$ in both constructions. Sending $`k`$ to infinity gives $`R/\mu\to s/2`$ by the upper bound in (1). In particular $`R-\mu\to+\infty`$ if $`s\ge3`$.

**Adjacency.** Put weight 1 on each old vertex and 2 on each new
vertex. An old vertex sees total weight at most $`k+4`$, and a new
vertex at most $`2k+2`$. The maximum of the neighbor weight divided by
the vertex weight gives $`\rho\le k+4`$. To see this, maximize the ratio
of the absolute value of an eigenvector coordinate to its weight and
apply the eigenvalue equation there. Along with the trace bound below,
this proves the second supremum in (1).

The same graph does both jobs. If $`a<s/2`$ and $`b<s`$, take the
appropriate parity of chain with $`s`$ blocks and let $`k`$ grow.
Both $`R-a\mu`$ and $`R-b\rho`$ tend to infinity. This includes negative
coefficients by replacing them with zero. The
[formal proof](../../formal/Cazenave/ChainGrowth.lean) chooses a single
square block size for any requested error and proves the exact threshold
for bounding $`R-\mu`$ at fixed rank. Its parameter $`s`$ counts the
links, so it has one more block than links.

## Four explicit tests and a quadratic replacement

Each graph below breaks the proposed bound.

| ID | Proposed upper bound on $`R`$ | Construction | Vertices |
|---|---|---|---:|
| 481680 | $`q^2+\mu`$ | Even chain, $`s=3,k=100`$ | 602 |
| 477903 | $`2^q+\mu`$ | Same graph | 602 |
| 501180 | $`(q+\rho)^{\sqrt2}`$ | Even chain, $`s=16,k=32`$ | 1,039 |
| 2322190 | $`\operatorname{diam}(G)(q+\rho)`$ | Universal vertex over eight disjoint $`K_{12,12}`$ | 193 |

For the 602-vertex graph, the outer blocks have 20,000 edges with endpoint degrees 100 and 101. The middle block has 10,000 edges with degrees 100 and 102. The 400 connector edges have degrees at most 102 and 200. Bounding each square root from above gives

```math
R > \frac{20000}{100.5}+\frac{10000}{101}+\frac{400}{143}>300.
```

For the [weighted eigenvalue estimate](HUBS.md#entries-481680-and-477903), use weight 9.9 on the connectors and 1 elsewhere. The resulting bounds are at most 221.8 on X, 200 on Y and $`200\cdot109/99`$ on the connectors. Thus $`\mu<222`$, so both corrections at $`q=6`$ fail. In fact (1) rules out replacing them by **any** finite function of $`q`$ alone at that rank.

For the third test, write the bipartite adjacency matrix with sides $`\bigcup X_i`$ and all other vertices. The row sums of the square on the first side are at most $`k^2+4k`$, counting two-step walks. Its spectral radius is $`\rho^2`$, so $`\rho\le k+2`$. Thus $`q+\rho\le66`$ and $`R\ge497`$. Now $`\sqrt2<10/7`$ and $`66^{10}<497^7`$.

For the last test, join one new vertex to all vertices of $`s`$ disjoint $`K_{k,k}`$. The diameter is 2. Adding one row and column gives $`q\le2s+2`$. A positive vector constant on the old vertices gives $`\rho=(k+\sqrt{k^2+8sk})/2`$. The old edges alone give $`R\ge sk^2/(k+1)`$. For $`s=8,k=12`$ this is greater than 88 while $`2(q+\rho)<80`$. Taking $`s=k\to\infty`$ even rules out any fixed multiple of $`q+\rho`$ at diameter 2.

A useful replacement is

```math
R\le\lfloor q/2\rfloor\rho\le q\rho/2\le (q+\rho)^2/8.
```

To get the rounding in the first inequality, return to the eigenbasis of $`N`$. Each unit vector there has adjacency quadratic form between $`-\rho`$ and $`\rho`$. Indeed, taking absolute values of its coordinates bounds the absolute quadratic form from above, and the new vector still has norm one. The positive and negative normalized eigenvalues each contribute at most $`\rho\lfloor q/2\rfloor`$ to the trace $`2R`$. The [Lean proof](../../formal/Cazenave/RankReplacement.lean) uses this argument for both matrices, with intervals $`[0,\mu]`$ for the Laplacian and $`[-\rho,\rho]`$ for adjacency.

In an eigenbasis of $`A`$, the same trace $`2R=\operatorname{tr}(AN)`$ is bounded above by the graph energy $`\sum_i|\lambda_i|\le q\rho`$. See [Arizmendi and Arizmendi](https://doi.org/10.1016/j.laa.2020.09.025) for the energy inequality and its equality cases. The constant $`1/8`$ is sharp already on $`K_{2,2}`$. It is also sharp in the limit of connected graphs of growing rank. Set $`k=2s`$ in the even chain to get

```math
\frac{R}{(q+\rho)^2}\ge\frac{2s^2-s+1}{(4s+2)^2}\longrightarrow\frac18.
```

In fact every smaller constant fails at **every sufficiently large
rank**, including odd ranks. Set $`k=q`$ and $`s=\lfloor q/2\rfloor`$.
Then $`R\ge s(q-2)\ge(q-1)(q-2)/2`$ and $`\rho\le q+4`$, so

```math
0\le (q+\rho)^2/8-R \le (2q+4)^2/8-(q-1)(q-2)/2
=7q/2+1\le4q.
```

Dividing by $`(q+\rho)^2\ge q^2`$ gives a deficit of at most $`4/q`$
in the ratio. [Lean verifies this estimate](../../formal/Cazenave/ChainQuadratic.lean).
No smaller exponent works with a uniform constant.

[Back to the result](README.md)
