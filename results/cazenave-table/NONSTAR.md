# A sharp lower bound away from stars

[Result](README.md) · [Row 11](ROW-11.md) · [Lean](../../formal/Cazenave/Induction.lean)

The radius-two case of [row 11](ROW-11.md) uses this estimate. Here $`R`$ is the Randić index, $`m`$ the number of edges, $`s=n-1`$ and $`\rho`$ the largest adjacency eigenvalue. By Rayleigh’s principle at $`(\sqrt{d_v})_v`$ and Cauchy–Schwarz, $`m\le\rho R`$, a bound of Favaron, Mahéo and Saclé.

For $`s\ge2`$, a connected graph other than a star satisfies

```math
R\ge h(s)=\sqrt{s}+\tfrac12-\frac{2-\sqrt2}{\sqrt{s}}. \tag{1}
```

The star with one edge added between two leaves attains this bound. We give a direct proof including the equality condition.

**Starting graphs.** If every vertex has degree at least 2, the sum of the neighbor degrees at $`v`$ is at most $`2m-2s+d_v`$. Indeed, apart from $`v`$ itself the $`s-d_v`$ nonneighbors contribute at least $`2(s-d_v)`$. Multiply by a positive Perron vector and sum over $`v`$. The left side is the scalar product of that vector with $`A^2\mathbf1`$. The result is
$`\rho^2\le 2m-2s+\rho`$.
Consequently

```math
R\ge\frac{\rho}{2}+\frac{s}{\rho}-\frac12
   \ge \sqrt{2s}-\frac12\ge h(s).
```

After multiplication by $`\sqrt{s}`$ the last difference factors as
$`(\sqrt2-1)(\sqrt{s}-1)(\sqrt{s}-\sqrt2)`$.
It vanishes for $`s\ge2`$ only at $`s=2`$, which here gives the triangle.

A graph containing a cycle can be reduced to such a starting graph by removing leaves until none remain. It stays connected and keeps the cycle. A tree other than a star contains a four-vertex path, since its diameter is at least three. Keep that path and remove leaves outside it, choosing a vertex farthest from the path each time. On the path $`R=\sqrt2+1/2>h(3)`$, equivalent to $`\sqrt6>1+\sqrt2`$. In either construction the graphs remain nonstars as we put back the leaves.

**Adding a leaf.** Suppose $`G`$ is obtained from $`H`$ by adding a leaf at $`v`$. Use $`s=|V(G)|-1`$ and let $`d`$ be the **new** degree of $`v`$, so $`2\le d\le s`$. Put

```math
b=1-1/\sqrt2,\quad F(x)=\sqrt{x}-\sqrt{x-1},\quad
 J(x)=1/\sqrt{x-1}-1/\sqrt{x}.
```

Only edges incident to $`v`$ change their contribution. Comparing the old $`d-1`$ neighbors with leaves gives the identity

```math
R(G)-R(H)=F(d)+J(d)
 \sum_{u\sim_H v}\left(1-\frac1{\sqrt{d_H(u)}}\right). \tag{2}
```

Every old neighbor of degree at least 2 contributes at least $`b`$ to this sum. The desired increment is $`h(s)-h(s-1)=F(s)+2bJ(s)`$.

- If $`d=s`$, then $`v`$ is universal in $`H`$. Since $`H`$ is a nonstar, two of its other vertices are joined by an edge. This gives the increment. Equality requires exactly two old neighbors of degree 2 and all others of degree 1. This is precisely a star with one extra edge.
- If $`d<s`$, a shortest path from $`v`$ to an old nonneighbor gives at least one neighbor of degree at least 2. Both $`F`$ and $`J`$ decrease on $`x>1`$, by rationalizing their differences. Also

```math
F(x)-\frac1{2\sqrt{x}}
   =\frac1{2\sqrt{x}(\sqrt{x}+\sqrt{x-1})^2}
```

decreases. Thus $`F(d)-F(s)\ge F(s-1)-F(s)\ge J(s)/2`$. Since $`b<1/2`$, the increment is strictly greater than $`F(s)+2bJ(s)`$.

This proves (1), including equality. Directly summing the $`s-2`$ leaf edges, two center-to-degree-two edges and one edge between the degree-two vertices confirms the value $`h(s)`$.

The Lean theorem `sharp_nonstar` proves the inequality in (1). The equality case is proved here on paper only.

[Back to the result](README.md)
