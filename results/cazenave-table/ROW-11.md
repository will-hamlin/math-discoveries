# The Randić index, radius and maximum degree

[Result](README.md) · [Prior work](README.md#prior-work)

**A proof with a Lean formalization.** In every finite connected simple graph on at least two vertices, let $`r`$ be the radius, $`\Delta`$ the maximum degree, $`\rho`$ the largest adjacency eigenvalue and $`R=\sum_{uv\in E}1/\sqrt{d_ud_v}`$, with edges counted once. We prove

```math
1+R>r+\log\Delta\ \ge\ r+\log\rho .                 \tag{1}
```

Logs are natural. The second step is the maximum row sum bound. This addresses [Cazenave, Table 1, row 11](https://arxiv.org/pdf/2611.03879v2#page=3), corpus #1360085. The argument includes a finite rational calculation, which Lean checks. [Ke’s earlier proof](README.md#prior-work) uses the same kind of path.

The diameter argument starts with one geodesic. That can be too short for the radius. [Fan Chung's proof in Erdős, Saks and Sós, Theorem 2.2](https://users.renyi.hu/~p_erdos/1986-08.pdf#page=4) joins two shortest paths. We use a different choice of starting vertex so that the distances are measured in the original graph. A bound on contacts with the resulting path lets us account for the logarithmic term.

A [separate proof proposal for a sharp constant](https://isitsolved.com/journal/2612.01524/the-sharp-positive-gap-between-the-randic-index-and-the) gives $`R-r\ge 2/\sqrt3+1/\sqrt6+1/\sqrt2-2`$ for $`\Delta\ge3`$. It would give a stronger bound than (1) when $`\Delta=3`$. The proof here does not assume it. The new consideration for (1) is a correction that grows with the maximum degree.

## 1. Small radius and the choice of a starting vertex

First, $`R\ge\sqrt{n-1}`$. Indeed, the row sums of $`A^2`$ are at most $`2|E|-(n-1)`$, since a vertex and its nonneighbors have total degree at least $`n-1`$. Rayleigh at $`(\sqrt{d_v})_v`$ gives $`\sum_{uv\in E}\sqrt{d_ud_v}\le |E|\rho`$. Thus Cauchy–Schwarz yields $`\rho R\ge |E|\ge(\rho^2+n-1)/2`$, as required.

The function $`t-2\log t`$ on $`t>0`$ has minimum $`2-2\log 2>0.6`$. This proves (1) for $`r=1`$. If $`r=2`$ there is no universal vertex, so $`s=n-1\ge\Delta+1`$ and the graph is a nonstar. The [nonstar estimate](NONSTAR.md), equation (1) there, gives

```math
R\ge\sqrt{s}+\tfrac12-(2-\sqrt2)/\sqrt{s}
   \ \ge\ \sqrt\Delta+\tfrac12-(3/2-\sqrt2)/\sqrt{\Delta+1}
   \ >\ \sqrt\Delta+0.4>1+\log\Delta .
```

Here the middle expression uses the increasing lower bound at $`s=\Delta+1`$ and $`\sqrt{\Delta+1}-\sqrt\Delta\ge1/(2\sqrt{\Delta+1})`$. That nonstar estimate has an elementary proof independent of (1).

Now $`r\ge3`$. Write

```math
F(x)=\{y:d(x,y)\ge r\}.
```

Choose $`c`$ minimizing $`|F(c)|`$. All the sets are nonempty. Follow a shortest path from $`c`$ to any point of $`F(c)`$, stopping at $`v_r`$ after exactly $`r`$ edges. Write $`v_i`$ for its successive vertices. Then $`v_r\in F(c)\setminus F(v_2)`$ because the path from $`v_2`$ takes only $`r-2`$ edges. Minimality implies that **some point belongs to $`F(v_2)\setminus F(c)`$**. This observation works even when a center has many farthest vertices. See the [formal lemma](../../formal/Cazenave/Rays.lean).

## 2. Obtain a long induced path with controlled contacts

Choose $`w\in F(v_2)\setminus F(c)`$. By the triangle inequality $`l=d(c,w)`$ lies in $`\{r-2,r-1\}`$. Take a shortest path $`c,w_1,\ldots,w_l=w`$. Indices are distance levels from $`c`$.

For $`i\ge2`$, equality or adjacency of $`v_i,w_j`$ with $`j\ge1`$ would give
$`d(v_2,w)\le i-2+1+l-j\le l`$, since $`i-j\le1`$. Also $`v_1=w_1`$ is impossible. The only possible cross edge is $`v_1w_1`$, and it requires $`l=r-1`$, by $`r\le1+1+l-j`$. Join the paths through $`c`$, or use this cross edge and omit $`c`$ if it exists. The result is induced and has at least $`2r-1`$ vertices. Keep a consecutive subpath $`P`$ of exactly $`2r-1`$ vertices.

Each level contains at most two vertices of $`P`$. Every outside vertex has **at most four** neighbors on $`P`$. All its neighbors lie in three consecutive levels. If it sees both $`v_i`$, $`i\ge2`$, and $`w_j`$, $`j\ge1`$, the two-edge route between them gives $`r\le i-2+2+l-j`$, forcing $`i>j`$. Thus the only possible repeated level among the path neighbors is level one. This also covers a vertex omitted in taking the subpath.

Write $`S=V(G)\setminus V(P)`$, $`b=|S|=n-2r+1`$, $`t=\sqrt\Delta`$. We have $`b\ge\Delta-1`$. Here is a direct [order bound](../../formal/Cazenave/RadiusOrder.lean). Start a longest shortest path $`p_0,\ldots,p_h`$ from a vertex $`z=p_0`$ of maximum degree. The path and all neighbors of $`z`$ together give $`h+\Delta`$ vertices. If $`h\ge2r-2`$ this suffices.

Otherwise let $`i=h-r+1`$. Choose $`y`$ at distance at least $`r`$ from $`p_i`$ and a shortest path $`z=q_0,\ldots,q_s=y`$. Then $`r-i\le s\le h`$. The final $`r-i-1`$ vertices of this second path are new. Indeed their indices satisfy $`j\ge s-(r-i)+2\ge2`$, so none is a neighbor of $`z`$. If $`q_j`$ lies on the first path, its level forces $`q_j=p_j`$. For $`j\ge i`$ the route from $`p_i`$ to $`y`$ has length at most $`s-i\le r-1`$. For $`j<i`$ its length is at most $`i+s-2j<r`$. Both contradict the choice of $`y`$. Counting gives $`n\ge h+\Delta+r-i-1=2r+\Delta-2`$, as needed.

## 3. Set the required gain

Use the [path loss calculation](ROW-22.md#1-separate-the-loss-on-the-path-from-the-gains-outside-it). At a vertex $`i`$ of $`P`$, let $`x`$ be its full degree, $`e`$ its path degree and $`w`$ its incident weight in $`R(P)`$. The three types $`(e,2w)`$ are

```math
(1,\sqrt2),\quad (2,2),\quad(2,1+\sqrt2).
```

The last type occurs only at the two positions next to the ends. Call them special. The loss on path edges in twice the index is at most the sum, over incidences from $`S`$ to $`P`$, of

```math
\ell=\frac{2w}{\sqrt x(\sqrt x+\sqrt e)}
                =\frac{2w(1-\sqrt{e/x})}{x-e}.
```

Indeed, on a path edge the loss factor $`1-q_iq_j`$ is at most $`(1-q_i)+(1-q_j)`$ for $`q_i=\sqrt{e_i/x_i}`$. Each used incidence has $`x>e`$.

Put $`H=2R(G)-2R(P)`$. Since $`2R(P)=2r-2+2\sqrt2-2`$, we need

```math
H+2\sqrt2-2>2\log\Delta .               \tag{2}
```

## 4. Maximum degrees 2 through 323

The path has a useful extra property. Choose a vertex at distance at least $`r`$ from its middle. Every path vertex is reachable in $`r-1`$ steps, and every interior vertex in at most $`r-2`$. So this **remote vertex** lies in $`S`$, and its only possible path neighbors are the two ends. In particular it avoids both special positions. The [formal construction](../../formal/Cazenave/Frame.lean) records this alongside the four-contact bound.

For an outside edge of endpoint degrees $`d,d'`$, its contribution to $`2tR`$ is at least $`(2/\sqrt d-1/t)+(2/\sqrt{d'}-1/t)`$. This follows by multiplying $`(t/\sqrt d-1)(t/\sqrt{d'}-1)\ge0`$ by $`2/t`$. At an outside vertex $`v`$ let $`d`$ be its degree and $`p`$ its number of path neighbors. Thus $`tH`$ is at least the sum, over outside vertices, of

```math
E_d+\sum_{i\sim v,\ i\in P} B_i,\quad E_d=2\sqrt d-d/t,\qquad
 B_i=\frac{2(t/\sqrt x-1)}{\sqrt d}+\frac1t-t\ell_i .            \tag{3}
```

Indeed $`d(2/\sqrt d-1/t)=E_d`$, and each $`B_i`$ replaces one allowance by the actual edge contribution less its path loss.

Use this table of exact terminating decimals. The number $`q`$ is the target gain per outside vertex. The cost $`c_i`$ is $`A`$ at ordinary positions and $`C`$ at special positions. The supplement $`\sigma(d)`$ is zero when $`\beta=0`$. In the other rows it is $`0.110`$ for $`d\le3`$ and $`0.150`$ for $`d>3`$.

| $`\Delta`$ | $`q`$ | $`A`$ | $`C`$ | $`\beta`$ | $`\alpha=q-8A-2C`$ |
|---|---:|---:|---:|---:|---:|
| 2 | 1.000 | 0 | 0 | 0.110 | 1.000 |
| 3 | 1.200 | 0 | 0 | 0.110 | 1.200 |
| 4 | 1.290 | 0 | 0 | 0.110 | 1.290 |
| 5 | 1.320 | 0 | 0 | 0.110 | 1.320 |
| 6 | 1.340 | 0 | 0 | 0.110 | 1.340 |
| 7–12 | 1.400 | 0 | 0.022 | 0 | 1.356 |
| 13–60 | 1.500 | 0.008 | 0.040 | 0 | 1.356 |
| 61–190 | 1.600 | 0.040 | 0.120 | 0 | 1.040 |
| 191–323 | 1.600 | 0.065 | 0.180 | 0 | 0.720 |

Here is the only finite inequality needed. For $`1\le d\le\Delta`$ put

```math
\tau=\frac{E_d-q-\min(2,d)\sigma(d)}{\min(4,d)}.
```

Then $`\tau\ge0`$, and for every path type and $`e<x\le\Delta`$,

```math
\tau+B_i+\mathbf 1_{\rm special}\sigma(d)
       +c_i\max\{1,(d-3)/(x-e)\}\ge0.                           \tag{4}
```

**How the check works.** For each table row and each of the three path types, subdivide the integer triples $`(d,x,\Delta)`$ into boxes. In a box $`[a,b']\times[u,v]\times[L,U]`$ clip to $`u\ge e+1,\ L\ge\max(a,u),\ b',v\le U`$ and discard infeasible boxes. Take lower and upper enclosures of square roots in units of $`10^{-6}`$, using integer square roots.

The function $`2\sqrt d-d/t`$ increases on $`1\le d\le\Delta`$. Bound the numerator of $`\tau`$ below by $`2\sqrt a-a/\sqrt L-q-\min(2,b')\sigma(b')`$. Check that this is nonnegative before dividing by $`\min(4,b')`$. Put $`z=t/\sqrt x`$. Then

```math
B_i=2(z-1)/\sqrt d+1/t-z\,2w/(\sqrt x+\sqrt e).
```

Since $`z\ge1`$, a lower bound replaces the three radicals $`\sqrt d,t,\sqrt x`$ in the denominators by $`\sqrt{b'},\sqrt U,\sqrt u`$, respectively. Use $`\sigma(a)`$ and $`\max\{1,(a-3)/(v-e)\}`$ in the remaining terms. The resulting expression is affine in $`z`$. It suffices to check both ends of its enclosing interval

```math
\max\{1,\sqrt L/\sqrt v\}\le z\le\sqrt U/\sqrt u.
```

Round outward at every step. The [719 leaf checks](../../formal/Cazenave/GridProof.lean) use [rational arithmetic](../../formal/Cazenave/Tiles.lean). Lean verifies [the rounding directions](../../formal/Cazenave/Enclose.lean), [the extension to the full box](../../formal/Cazenave/Lift.lean) and [coverage of the integer domain](../../formal/Cazenave/GridBound.lean). A failed leaf test would only call for a finer box or a better estimate.

**Summing the charges.** Let $`a_j`$ count outside vertices at distance $`j`$ from the starting vertex $`c`$, using zeros elsewhere. Write $`W_j=\sum_{|k-j|\le2}a_k`$. At a path vertex of level $`j`$, $`x-e\le W_j`$. An adjacent outside vertex has at most four path neighbors, and its other neighbors lie in this window excluding itself. Thus $`d\le3+W_j`$ and the last term of (4) is at most $`c_i W_j/(x-e)`$. All incidences at this path vertex together cost at most $`c_i W_j`$.

At each outside vertex, $`p\le\min(4,d)`$, and at most $`\min(2,d)`$ of the incidences are special. So (4) gives a lower bound of $`q`$ in (3), less the column costs. This also covers $`p=0`$ by nonnegativity of $`\tau`$. The remote vertex keeps at least $`\beta`$ extra, since its whole supplement is unused.

Each outside vertex appears at most ten times in the sum of the $`W_j`$ over path positions, with at most two of these positions special. Since $`C\ge A`$, the total cost is at most $`(10A+2(C-A))b`$. This proves

```math
tH\ge\alpha b+\beta\ge\alpha(\Delta-1)+\beta .     \tag{5}
```

See [the incident edge](../../formal/Cazenave/SmallLocal.lean), [the remote vertex](../../formal/Cazenave/SmallInside.lean) and [the full sum](../../formal/Cazenave/FiniteDegree.lean).

## 5. The unbounded range

Assume $`\Delta\ge324`$. For $`v\in S`$ at level $`j`$ use the local bound

```math
M_v=\min\{\Delta,3+W_j\},\qquad m_v=\sqrt{M_v}.
```

This bounds every neighbor's degree by $`M_v`$. An outside neighbor has at most four path neighbors and cannot be its own neighbor. A path neighbor has at most two neighbors on the path. In both cases the other neighbors belong to the window. In particular $`M_v\ge3`$.

Give $`v`$ half the weight in $`2R`$ on each outside edge, both halves on each edge to the path, and charge $`\ell_i`$ for each such incidence. The outside-edge part is at least $`(d-p)/(\sqrt d\,m_v)`$. Reserve $`0.92/m_v`$, which is available when $`p=0`$. Otherwise divide the remaining outside-edge allowance by $`p`$, even if negative. At one incidence write $`m=m_v,\ z=m/\sqrt x\ge1`$. The amount before its charge is at least

```math
F=\frac{\sqrt d+p(2z-1)/\sqrt d-0.92}{p m}
         \ge\frac{g(z)}m,\qquad g(z)=\sqrt{2z-1}-0.23 .
```

For the last step put $`h=\sqrt{2z-1}`$. AM–GM gives $`2\sqrt p\,h`$ for the two positive terms. With $`s=\sqrt p\in[1,2]`$, the difference $`2sh-0.92-s^2(h-0.23)`$ equals $`(2-s)(sh-0.23(2+s))\ge0`$.

The [scalar estimate](../../formal/Cazenave/LargeEdge.lean) is

```math
\ell_i-F\le\frac{m^2-3}{B\,m(x-e)},        \tag{6}
```

where $`B=100`$ at ordinary positions and $`50`$ at special positions.

For $`1\le z\le5/3`$, concavity and the endpoint values give $`g(z)\ge0.77z`$. Also $`m\ell_i/z=2w/(\sqrt x+\sqrt e)\le0.77`$ in all three cases, by $`x\ge e+1`$. Thus (6) holds on this interval.

For $`z\ge5/3`$, use $`u=\sqrt{e/x}`$, with $`a=10/7`$ at ordinary positions and $`12/7`$ at special ones. Then $`a\ge2w/\sqrt e`$, $`m\ell_i\le azu/(1+u)`$, and $`(m^2-3)/x\ge z^2-3/2`$ since $`x\ge2`$. It suffices to prove

```math
(1-u^2)(azu/(1+u)-g)=az u-(az-g)u^2-g
              \le(z^2-3/2)/B.
```

If $`az\le2g`$ the left side is nonpositive. Otherwise the quadratic has maximum $`(az-2g)^2/[4(az-g)]`$. With $`h=\sqrt{2z-1}\ge3/2`$, $`z=(h^2+1)/2`$ and $`g=h-0.23`$, put

```math
P(h)=4900[4(az-g)(z^2-3/2)-B(az-2g)^2].
```

Its coefficients in descending powers of $`h`$ are

| $`a,B`$ | Coefficients |
|---|---|
| $`10/7,100`$ | 3500, −4900, −238373, 1390200, −2790246, 2326100, −698819 |
| $`12/7,50`$ | 4200, −4900, −166273, 830200, −1543546, 1315300, −451677 |

Both $`(1+y)^6P((3/2+4y)/(1+y))`$ and $`P(4+y)`$ have positive coefficients in each row, covering $`3/2\le h\le4`$ and $`h\ge4`$. This proves (6).

**Overlap estimate.** Write $`A_i=\sum_{|k-i|\le3} a_k,\ Y_i=\sum_{|k-i|\le5} a_k`$ and

```math
T=\sum_{v\in S}1/m_v,\quad f(y)=y/\sqrt{3+y},\quad U=\sum_i f(A_i).
```

All level sums have finite support. At a path vertex of level $`i`$, each outside neighbor satisfies $`m_v\le\sqrt{3+A_i}`$. Since $`m-3/m`$ increases, (6) costs at most $`f(A_i)/B`$ over all $`x-e`$ incidences there. There are at most two path vertices per level and only two special positions. As $`f(A_i)\le\sqrt b`$, summing gives

```math
H\ge0.92 T-2U/100-2\sqrt b/100 .         \tag{7}
```

For each $`v`$ in the window of $`A_i`$,

```math
\frac1{\sqrt{3+A_i}}\le\frac1{m_v}+\frac{m_v}{4(3+A_i)}
           \le\frac1{m_v}+\frac{\sqrt{3+Y_i}}{4(3+A_i)}.
```

The first inequality is $`(m_v-2\sqrt{3+A_i})^2\ge0`$. The second uses the inclusion of the radius-two window at $`v`$ in the radius-five window at $`i`$. Summing the second term costs at most $`f(Y_i)/4`$, by $`A_i\le Y_i`$. Also $`f(Y_i)\le f(A_{i-2})+f(A_{i+2})`$, since the two windows cover the larger one, $`f`$ is increasing and $`f(y)/y`$ decreases. Each $`v`$ is counted seven times in the first term. Hence $`U\le7T+U/2`$, giving $`U\le14T`$.

Finally $`T\ge b/t`$ and $`b\ge\Delta-1`$ imply $`\sqrt b\le1.5T`$. From (7) we have $`H\ge0.61T`$, giving (5) with $`\alpha=0.61,\ \beta=0`$. See [the window proof](../../formal/Cazenave/Windows.lean), [the per-vertex accounting](../../formal/Cazenave/LargeRows.lean) and [the sum](../../formal/Cazenave/LargeDegree.lean).

## 6. Finish the logarithm comparison

Since $`2\sqrt2-2>207/250`$, it suffices by (2) and (5) to prove

```math
4t\log t < \alpha t^2 + (207/250)t + \beta-\alpha .
```

[Nine rational intervals](../../formal/Cazenave/LogRanges.lean) enclose all square roots required by the table and the final ray $`t\ge18`$. The two adjacent rows with the same $`\alpha,\beta`$ share one interval. Each inequality is proved using a tangent and a rational Taylor bound. [Lean checks](../../formal/Cazenave/RadiusLog.lean) the coverage, coefficients and passage back to $`\log\Delta`$. This proves (1).

[Back to the result](README.md)
