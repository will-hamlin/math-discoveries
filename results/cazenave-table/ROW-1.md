# Bound the second eigenvalue by deleting a vertex

[Result](README.md) · [Prior work](README.md#prior-work)

Let $`G`$ be a finite connected simple undirected graph of order $`n\ge2`$. Write $`A`$ for its adjacency matrix, $`L`$ for the ordinary Laplacian, and $`\lambda_2`$ for the second largest eigenvalue of $`A`$, **counting multiplicity**. Count each edge once in the Randić index $`R`$.

```math
\boxed{\displaystyle \operatorname{rank}_{\mathbb R}L+\lambda_2
       \ \le\ R^2,\qquad R=\sum_{ij\in E(G)}\frac1{\sqrt{d_i d_j}}.}
```

Equality holds precisely for $`K_{1,n-1}`$ with $`n\ge3`$. This is our translation of [Cazenave, Table 1, first row](https://arxiv.org/pdf/2611.03879v2#page=3), entry 635953. The [reference statement](../../formal/Cazenave/RankQuestion.lean) and [proof](../../formal/Cazenave/Result.lean) cover the entire range in Lean.

[Ke’s earlier proof](README.md#prior-work) uses a theorem on negative square energy. Here we can bypass that input. For a nonstar, remove a maximum-degree vertex. Very few edges may survive. This helps twice. It limits the second eigenvalue and gives us an achievable target for the extra contribution to $`R`$.

## A stronger intermediate inequality

Put $`s=n-1`$. Delete a vertex $`z`$ of maximum degree $`\Delta`$, leaving $`H`$. Write $`h_i=d_H(i)`$, $`V=\sum_i h_i`$, and $`q=\#\{i:h_i>0\}`$. Set $`M=V-q+1`$. We prove

```math
s+\lambda_2\ \le\ s+\sqrt M\ <\ R^2 \tag{1}
```

whenever $`n\ge7`$, there are no isolated vertices in $`G`$, and $`H`$ contains an edge. This part even permits disconnected graphs. In the connected case, deleting all edges at $`z`$ leaves no edge only for a star. Also $`\operatorname{rank}L=s`$ since the kernel of $`L`$ has one degree of freedom per component.

### Two uses of the same estimate

Let $`B`$ be the adjacency matrix of $`H`$. Every row sum of $`B^2`$ is at most $`M`$. For an active vertex $`i`$,

```math
\sum_{j\sim_H i}h_j
   =h_i+\sum_{j\sim_H i}(h_j-1)
   \le h_i+(V-q)-(h_i-1)=M.
```

An isolated vertex gives a zero row. By Cauchy–Schwarz,
$`\sum_i (Bf)_i^2\le \sum_j f_j^2 \sum_{i\sim_H j} h_i\le M\|f\|^2`$.
In the span of two orthonormal top eigenvectors of $`A`$, some nonzero vector vanishes at $`z`$. Its Rayleigh quotient is at least $`\lambda_2`$ and at most $`\sqrt M`$ by restriction to $`H`$.

For a second application, sum over **oriented** surviving edges and define

```math
T=\sum_{i\to j\text{ in }H}\frac1{\sqrt{(h_i+1)(h_j+1)}}.
```

Take $`f_i=\sqrt{h_i+1}`$ on active vertices and zero elsewhere. Then

```math
V^2\le T f^\top Bf\le T\sqrt M(V+q),\qquad
 V^2-M(V+q)=q(q-1)-V\ge0.
```

The first inequality is Cauchy–Schwarz on the $`V`$ arcs. Simplicity gives the last one. Hence $`T\ge\sqrt M`$.

See [the degree estimate](../../formal/Cazenave/RemovalEnergy.lean) and [the eigenvalue and rank arguments](../../formal/Cazenave/Second.lean).

### At most three neighbors

On an edge with degrees $`1\le x,y\le3`$,
$`1/\sqrt{xy}\ge(\sqrt3/4)(1/x+1/y)`$, by $`(3y-x)(3x-y)\ge0`$.
So $`R\ge (s+1)\sqrt3/4`$. Also $`M=1+\sum_i (h_i-1)_+\le2s-2`$.
Indeed if $`\Delta=3`$, each summand is at most $`2-\mathbf1_{i\sim z}`$, with three subtractions. Otherwise each is at most 1. For $`s\ge6`$,

```math
R^2-s\ge \frac{3(s+1)^2}{16}-s\ge s-\frac{45}{16}>\sqrt{2s-2}.
```

The middle difference is $`(s-6)(3s-8)/16`$. Squaring the positive sides proves the last step. See [the low-degree case](../../formal/Cazenave/RemovalBound.lean).

### At least four neighbors

Write $`D=\sqrt\Delta`$, $`x_i=\sqrt{d_i}`$, $`A_i=\sqrt{h_i+1}`$, $`a_i=\min(D,A_i)`$ and $`\chi_i=\mathbf1_{i\sim z}`$. Thus $`x_i\le a_i`$. Our aim is

```math
2DR\ \ge\ s+D^2+\gamma T,\qquad
 \gamma=
 \begin{cases}
 D^2/6 & 2\le D\le 1+\sqrt2,\\
 D-D/(\sqrt2+1)-\sqrt2/(D+1)&D>1+\sqrt2 .
 \end{cases} \tag{2}
```

The second expression exceeds 1. On subtracting 1 and multiplying by $`(\sqrt2+1)(D+1)`$ it factors as
$`(D-1-\sqrt2)(\sqrt2 D+\sqrt2+1)`$.
Consequently $`s\gamma\ge D^2`$, strictly when $`s=D^2\ge6`$.

**How to find the endpoint contribution.** At a neighbor of $`z`$, the two arcs on $`iz`$ already contribute $`2/x_i`$ to $`2DR`$. To reach 2, the $`2h_i`$ remaining incident arcs must each give that endpoint
$`(1-1/x_i)/(x_i^2-1)=1/x_i-1/(x_i+1)`$ when $`x_i>1`$. This suggests using
$`\tau_i=1/x_i-1/(a_i+1)`$ everywhere.

On each oriented edge of $`H`$ we have

```math
\frac{D}{x_i x_j}\ge \tau_i+\tau_j+\frac{\gamma}{A_i A_j}. \tag{3}
```

To see this, the residual $`D/(xy)-1/x-1/y`$ can only decrease on raising $`x,y`$ to $`a_i,a_j`$, since multiplying it by $`D`$ and adding 1 gives $`(D/x-1)(D/y-1)`$. Replace $`A_i,A_j`$ in the last denominator by the smaller $`a_i,a_j`$. It now suffices, on ordering the endpoints as $`\sqrt2\le a\le b\le D`$, to show

```math
b/(a+1)+a/(b+1)\le D-\gamma .
```

The left side increases with $`b`$ in this range. For $`b=D`$ the expression is convex in $`a`$, so its maximum is at $`\sqrt2`$ or $`D`$. The difference of the value at $`D`$ and the value at $`a`$ has sign given by $`(D-a)(a+1-D)`$. Thus in the larger range the maximum is at $`\sqrt2`$. In the smaller range it is $`2D/(D+1)`$, and
$`D-2D/(D+1)-D^2/6=D(D-2)(3-D)/(6(D+1))\ge0`$.

Each remaining vertex receives $`2\chi_i/x_i+2h_i\tau_i\ge1+\chi_i`$. At a neighbor this is an identity, including the degree-one case. Otherwise $`h_i=x_i^2`$, $`a_i>1`$, and

```math
2x_i^2\tau_i-1=\frac{2(x_i-1)(a_i-x_i)+a_i-1}{a_i+1}>0.
```

Summing gives (2), strictly if $`s>D^2`$. To finish, use

```math
(s+D^2+\gamma T)^2-4D^2(s+T)
   =(s-D^2-\gamma T)^2+4T(s\gamma-D^2).
```

When $`s=D^2`$, the last term is strictly positive. Otherwise (2) was strict. This proves $`R^2>s+T\ge s+\sqrt M`$.

The [scalar inequalities](../../formal/Cazenave/RemovalAlgebra.lean), [sum over the remaining edges](../../formal/Cazenave/RemovalCharges.lean) and [application to nonstars](../../formal/Cazenave/RemovalGraph.lean) formalize these steps.

## Where the stronger bound stops

On $`K_6`$, $`R^2-s=4=\sqrt M`$ but $`\lambda_2=-1`$. On $`K_3`$, $`R^2-s=1/4<\sqrt M=1`$. A direct test of (1) on six vertices, [six.py](six.py), has 2,108 strict cases, one complete graph and one star after filtering the 5,120 choices of a degree and a mask. These are labelled representatives with the chosen maximum-degree vertex's neighbors first. This test is separate from the proof.

### Check small graphs using a rank-one subtraction

Here is a reusable upper certificate for $`\lambda_2`$. Choose a marked set with indicator $`m_i`$, and positive weights $`w_i`$. Toggle edges **within** that set and let $`C`$ be the resulting adjacency matrix. Then

```math
\lambda_2\le \max_i \left(\frac{\sum_j C_{ij}w_j}{w_i}-m_i\right). \tag{4}
```

Choose a nonzero vector in the top two-dimensional eigenspace span with $`m^\top x=0`$. Subtracting $`mm^\top`$ from the adjacency matrix leaves its quadratic form at $`x`$ unchanged. The diagonal becomes $`-m_i`$ and the absolute off-diagonal entries become $`C_{ij}`$. Apply
$`2|x_i x_j|\le x_i^2 w_j/w_i+x_j^2 w_i/w_j`$ to each pair. The [Lean lemma](../../formal/Cazenave/Marked.lean) works at every order. For a strict target $`B\ge0`$, every vertex of degree at least $`B(B+1)`$ must be marked. This explains the role of vertices of degree at least two near the threshold 1.

For $`n\le6`$, let $`U=\sum_{i\to j}\lfloor1000/\sqrt{d_i d_j}\rfloor`$ over both orientations in $`G`$. This is at most $`2000R`$. It suffices to find marks and weights with

```math
4\,000\,000\left(\sum_j C_{ij}w_j+s w_i\right)
   < (U^2+4\,000\,000\,m_i)w_i\quad\text{for every }i.
```

For example on the path $`P_4`$, mark its internal vertices and give weights $`8,5,5,8`$ in path order. Toggling removes the middle edge. Formula (4) gives $`\max(5/8,8/5-1)=5/8`$, below the true gap $`R^2-3=\sqrt2-3/4`$.

The finite proof tries four simple choices. Let $`S`$ be the set of vertices of degree at least two.

| Marked vertices | Weights |
|---|---|
| $`S`$ | All 1 |
| All vertices | $`n-d_i`$ |
| $`S`$ | 5 on $`S`$, 8 elsewhere |
| $`S`$ plus one vertex, trying each | All 1 except at order 5, where weights are 2 on $`S`$ and 3 elsewhere |

There are at least two vertices in $`S`$ in any connected nonstar. Otherwise walks to the only possible high-degree vertex could never leave its closed neighborhood, giving a star. Put one such vertex last, arrange its $`k`$ neighbors first, and allow all edges among the other vertices. For each order $`n=3,4,5,6`$ this gives $`(n-2)2^{\binom{n-1}2}`$ masks. The [coverage proof](../../formal/Cazenave/Encode.lean) constructs the permutation and bit encoding. The [integer calculation](../../formal/Cazenave/Sieve.lean) skips only isolated-vertex cases and cases with no other high-degree vertex. Lean checks [all 4,306 masks](../../formal/Cazenave/Batch.lean) by kernel reduction. The [interpretation proof](../../formal/Cazenave/Certificate.lean) bounds the rounded terms and transfers every row back to the original vertices.

### Stars

Here $`R=\sqrt s`$. At order two the second eigenvalue is $`-1`$, giving strict inequality. At order at least three the adjacency form vanishes on the hyperplane with center coordinate zero, so $`\lambda_2\le0`$. Duplicate leaf rows give a zero eigenvalue. The trace is zero, so the second eigenvalue cannot be negative. See [the equality proof](../../formal/Cazenave/Equality.lean).

[Back to the result](README.md)
