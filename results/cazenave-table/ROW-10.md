# A large clique with inexpensive branches

[Result](README.md) · [Prior work](README.md#prior-work)

**Counterexample and sharp bound.** For a finite connected simple graph on at least two vertices let $`R`$ be the Randić index, $`\rho`$ the adjacency spectral radius and $`r`$ the radius. [Cazenave, Table 1, row 10](https://arxiv.org/pdf/2611.03879v2#page=3) asks whether

```math
\rho+\log r\le2R . \tag{1}
```

This is #2595014 in the [author's archive](https://www.lamsade.dauphine.fr/~cazenave/papers/preuves_spectrales.zip). The logarithm is natural.

The answer is **no**. For every fixed integer $`r\ge1`$,

```math
\inf_{\operatorname{rad}(G)=r}\{2R(G)-\rho(G)\}=1.
```

Equality occurs precisely on complete graphs, so for each $`r\ge3`$ the proposed bound fails on infinitely many graphs. [Ke found nearly the same counterexample earlier](README.md#prior-work).

## The concrete graph

Take a clique of size $`k=82^4=45{,}212{,}176`$. Choose disjoint subsets $`S,T`$ of size $`m=82^2=6{,}724`$. Add a vertex $`u`$ joined to every vertex of $`S`$, and a vertex $`v`$ joined to every vertex of $`T`$. Give each of $`u,v`$ one new leaf. Add no other edges.

The leaves are at distance five. Every clique vertex reaches both leaves in at most three steps. Hence the radius is three. The constant vector on the clique extended by zero has adjacency Rayleigh quotient $`k-1`$, so $`\rho\ge k-1`$.

Each of the $`k(k-1)/2`$ original edges contributes at most $`1/(k-1)`$ to $`R`$. The vertices in $`S\cup T`$ have degree $`k`$. Each connector has degree $`m+1`$. The $`m`$ edges from $`u`$ into $`S`$ contribute $`m/\sqrt{k(m+1)}<1/82`$, and its leaf edge contributes $`1/\sqrt{m+1}<1/82`$. The other branch contributes the same. Thus

```math
2R-\rho < 1+8/82=45/41
        < 88583/80640
        =\sum_{j=0}^4\frac{1}{(2j+1)4^j}
        <\log3 .
```

The last comparison comes from $`2\operatorname{atanh}(1/2)`$. No large numerical eigensolve is needed.

## Why this works for any fixed radius

A large clique almost attains $`2R-\rho=1`$. A long ordinary path would raise $`R`$ by a fixed amount per step. Instead make the sizes of the distance layers fall so quickly that the total edge weight **between** any two consecutive layers is small.

Fix $`r\ge2`$ and an integer $`q\ge2`$. Start at each outer tip with
$`t_{r-1}=t_{r-2}=1`$. For $`j=r-2,r-3,\ldots,0`$ put

```math
t_{j-1}=q^2 t_j t_{j+1}^2,\qquad k=t_{-1}.
```

Choose two disjoint sets of size $`t_0`$ inside $`K_k`$, possible because $`k\ge4t_0`$. They are the first layers of two branches. Within either branch put $`t_j`$ new independent vertices in layer $`j`$ for $`1\le j\le r-1`$, joining every vertex to every vertex of the preceding layer. There are no other new edges.

The two tips have distance $`2r-1`$, and all clique vertices have eccentricity at most $`r`$. This proves the radius claim. Each vertex of layer $`j\ge1`$ has degree at least $`t_{j-1}`$. Each layer-zero vertex has degree at least $`k=t_{-1}`$, since it has a new neighbor. Each boundary therefore contributes at most

```math
\frac{t_jt_{j+1}}{\sqrt{t_{j-1}t_j}}=\frac1q .
```

The same test vector gives

```math
2R-\rho\le 1+\frac{4(r-1)}q .
```

For the reverse bound, $`m_E\le\rho R`$ for $`m_E`$ edges, by the Rayleigh quotient at $`(\sqrt{d_v})`$ and Cauchy–Schwarz. Also $`\rho^2\le2m_E-n+1`$ by the maximum row sum of $`A^2`$. Indeed the degrees at a vertex and all its nonneighbors total at least $`n-1`$. Hence

```math
2R-\rho\ge(n-1)/\rho\ge1.
```

Equality forces $`\rho=n-1`$. The bound on $`\rho^2`$ now gives $`2m_E\ge n(n-1)`$, so the graph is complete. Conversely $`K_n`$ gives equality and radius 1. Letting $`q\to\infty`$ proves the formula for the infimum. The two elementary spectral inputs are also discussed in [Cazenave, Section 4](https://arxiv.org/pdf/2611.03879v2#page=14).

[Back to the result](README.md)
