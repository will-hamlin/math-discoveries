# Why trees eventually need more dots

**Result.** Let $T$ be any finite tree on $N$ vertices whose blank
LinkStones value is $k\ge1$. Let $L=\lfloor\log_2 k\rfloor$. Then

$$N\ge (6L-73)k+12.$$

In particular, for $k\ge2^{64}$ every tree requires at least $311k+12$
vertices. The [construction with cycles](PROOF.md#2-what-happens-for-large-piles)
needs at most $310k$ and has diameter at most two. This is a sufficient
threshold. The [six-dot example](PROOF.md#1-a-board-in-your-notebook)
already saves one dot for $k=3$.

Allowing the cutoff in the proof to grow shows that every tree needs
at least order $k\log k\log\log k$ vertices. No restriction is placed
on degree or diameter. The same proof works for forests using a single
opening vertex, so other components stay inaccessible.

## 1. Count the choices that matter

Pick one representative vertex for each possible opening score
$0,\ldots,k-1$. All these scores must occur by the definition of value.
Call these $k$ vertices the representatives. Root the tree arbitrarily,
and call a vertex live if it or a descendant is a representative.
The live vertices form a subtree containing the root.

For each representative $v$ let $d_v$ count its live children. Let
$B_v$ be the total size of the subtrees hanging from its other children.
Then

$$\sum_v d_v\le k,\qquad \sum_v B_v\le N-k.$$

Every live vertex except a live root contributes once as a child, and
every live nonrepresentative has at least one live child. This gives the
first inequality, also with multiple roots. The subtrees charged in the
second sum are disjoint and contain no representative.

Suppose the opening at $v$ leaves score $j$. The next player may mark
any nonempty subset of its neighbors. These moves must give all the
scores below $j$. Count also the empty subset to record $j$ itself.
We need at least $j+1$ distinguishable options.

The parent and live children provide at most $2^{1+d_v}$ choices.
Among the remaining children, group subtrees of the same rooted shape.
If a shape occurs $m$ times, its contribution is at most $m+1$. Indeed,
the selected count suffices. Permuting identical copies fixes the
opener and carries any choice of that size to any other. Relabeling
preserves the move rule and hence all scores by induction.

One may give siblings arbitrary orders throughout and group only
identical **ordered** shapes. This can split a group, which is safe for
an upper bound. For a group of size-$s$ subtrees the cost is $ms$ of
the $B_v$ vertices.

## 2. Six times the logarithm

For $s\ge6$ we have $(m+1)^6\le 2^{6m}\le2^{sm}$. For smaller
subtrees, use $(m+1)^6\le2^{sm+c_s}$ with the following allowances.

| Size $s$ | 1 | 2 | 3 | 4 | 5 |
|---|---:|---:|---:|---:|---:|
| Ordered rooted shapes | 1 | 1 | 2 | 5 | 14 |
| Allowance $c_s$ per shape | 12 | 6 | 4 | 2 | 1 |

For each column check $0\le m\le8$ directly. Thereafter the left side
grows by a factor at most $(10/9)^6<2$ per step. Removing the root
gives an ordered forest on $s-1$ vertices. If $a_n$ counts ordered
forests, splitting off the first root leaves its descendants and the
remaining forest, so $a_0=1$ and $a_{n+1}=\sum_{i=0}^n a_i a_{n-i}$.
This gives the displayed counts. The total allowance is
$12+6+8+10+14=50$.

Multiply the option bounds for one vertex and take six times the binary
logarithm. We obtain

$$6\log_2(j+1)\le 6(1+d_v)+50+B_v.$$

Upon summing, the right side is at most $61k+N$. The left side is
at least six times the sum of the corresponding integer parts.
For $1\le i\le L$ at least $k-2^i$ of the numbers $1,\ldots,k$ are
at least $2^i$. Counting those thresholds gives

$$\sum_{j=0}^{k-1}\lfloor\log_2(j+1)\rfloor
\ge Lk-2^{L+1}+2 \ge (L-2)k+2.$$

Rearranging yields the advertised inequality. The extra 12 comes
from keeping the constant term in this geometric sum.

## 3. Allow any cutoff

For each integer $r\ge2$, repeat the proof with exponent $r$. Sizes
$s\ge r$ again require no allowance. At every smaller size use the
uniform bound

$$(m+1)^r\le2^{r^2+m}\le2^{r^2+sm}.$$

Indeed $1+m\le r(1+\lfloor m/r\rfloor)\le2^{r+\lfloor m/r\rfloor}$.
There are at most $4^{r-1}$ ordered shapes of size below $r$, counting
all these sizes together. Remove the root, and encode an empty forest
by 0 or a first tree and remaining forest by 1 followed by the codes
for its child forest and the rest. This recursive code is uniquely
parsable and has length $2n+1$ on $n$ vertices. Pad with zeros to length
$2(r-1)$.

The same sum now gives the [checked integer bound](lean/Growth.lean)

$$rLk+2r+k\le (4r+r^2 4^{r-1})k+N.$$

When $4^{2r}\le L$ this implies $N\ge(r-1)Lk$, since
$4r+r^2 4^{r-1}\le4^{2r}$. Already $r=\lfloor\log_4(L)/2\rfloor$
for large $L$ gives the stated growth rate. A slightly stronger
asymptotic consequence on paper follows by taking
$r=\lfloor\log_4 L-3\log_4\log_4 L\rfloor$ for sufficiently large $L$.
Then $r^2 4^{r-1}=O(L/\log L)$ and

$$N\ge(1/2-o(1))\,k\log_2 k\log_2\log_2 k.$$

We have no matching construction on trees. The earlier
[diameter-four construction](../tree-values/PROOF.md) gives a quadratic
upper bound.

## 4. Formal scope

[Orient](lean/Orient.lean) uses the leaf test for a forest, that every
nonempty induced subgraph has a vertex of degree at most one. A cycle
violates it, and in an acyclic graph an endpoint of a longest path in
any induced subgraph supplies the vertex. Lean constructs a parent
map with decreasing rank from this condition. [Charges](lean/Charges.lean)
proves the two global budgets, [Swap](lean/Swap.lean) constructs the
sibling symmetries and [Multiplicity](lean/Multiplicity.lean) counts
the options. [Separation](lean/Separation.lean) proves the finite
factor gap and [Growth](lean/Growth.lean) proves the adjustable bound
for every eligible pair $L,r$. The asymptotic notation and the choice
of $r$ in real logarithms are deductions on paper.
