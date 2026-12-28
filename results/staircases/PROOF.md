# An independent proof of Lyudogovskiy’s Conjecture 6.1

*28 December 2026 · Developed with OpenAI Codex*

Earlier solutions by [Blake Stone](https://github.com/blakestone-x/math/blob/2f60be06333cfdec262077d444660198e731ae93/Combinatorics/Lyudogovskiy-Conjecture6-1-Partition-Graph-Stabilization-Edge-Jumps-1542/paper.tex), [Matthew Eucaristo](https://github.com/Matthew-Eucaristo/math-problems/blob/4f921c39127bb347a210658e1dc5337595db5ef0/problems/partition-offsets/README.md)
and [Infinilux](https://github.com/Infinilux/xiaoti-kuangzuo/blob/ac932119ed878fefa2138e3e59c521141cb4ddc7/adjacent-math/partition-graph-staircase/paper/StaircaseStabilityConjecture.md) also establish the conjecture.
The argument here uses a reversible operation on rows and a count of corners.

## The puzzle

Make two left-aligned shapes out of a total of $q$ unit squares. In each
shape the row lengths decrease weakly from top to bottom. Either shape may
be empty, and left and right are distinguished. Score one point for every
distinct positive row length on the left, and do the same on the right.
Keep just the pairs with the highest total score. Two such pairs are
connected if moving a single square, within or between the shapes, takes
one to the other. Count each connection once.

This is the graph $H(q)$ in Fedor B. Lyudogovskiy’s
[*Degree Maximizers near a Staircase in the Partition Graph*](https://arxiv.org/abs/2612.35794v1),
[§1](https://arxiv.org/pdf/2612.35794v1#page=2).
The following proves the four assertions of [Conjecture 6.1](https://arxiv.org/pdf/2612.35794v1#page=6).

Write $e(q)$ for the edge count. Throughout, $h$ and $k$ are integers
with $h\ge 0$ and $k\ge 1$.

| Family | All graphs in this range are isomorphic at fixed $h$ | Extra edges one step earlier |
|---|---|---|
| $q=k^2+h$ | $k\ge h+2$ | $e((h+1)^2+h)-e((h+2)^2+h)=2h^2+h+1$ |
| $q=k(k+1)+h$ | $k\ge h+1$ | $e(h(h+1)+h)-e((h+1)(h+2)+h)=4h^2-2h+2$ for $h\ge1$ |

![The six arrangements at three and seven squares. The four orange edges disappear.](staircases.png)

For example, take the second family with $h=1$. At $3$ squares there are
six best pairs and ten connections. At $7,13,21,31,\ldots$ squares, four
vertices form a complete graph and the other two are isolated. The proof
explains exactly which four connections disappear.

## 1. Look at the common part of a move

The cheapest shape with $a$ distinct lengths is the staircase
$\delta_a=(a,a-1,\ldots,1)$, of size $T_a=a(a+1)/2$. Set $T_0=0$.
Write $w(r)$ for the smallest total size that can achieve score $r$.
Balancing the two staircases minimizes their cost, since transferring one
step from $a$ to $b$ saves $a-b-1$ whenever $a\ge b+2$. Thus

$$
w(2k)=k(k+1), \qquad w(2k-1)=k^2.
$$

Let $r$ be the highest score at size $q$, so $w(r)\le q<w(r+1)$.
Any surplus can be added to a longest row. In the square family with
$0\le h<k$ we have $r=2k-1$. In the product family with $0\le h\le k$
we have $r=2k$.

Superimpose two adjacent pairs, aligning the two left shapes at their
upper left corners and doing the same for the two right shapes. Their
intersection has $q-1$ squares and their union has $q+1$. Both are again
pairs of valid shapes. Deleting one square can lower the score by at most
one. The intersection therefore scores either $r$ or $r-1$.

We first show that **all edges whose intersection scores $r$ persist**
as $k$ grows, even from the earliest allowed value. The other edges
account for the entire difference.

## 2. Grow every staircase by one step

The following map avoids having to match diagrams by a long list of cases.
Call one copy of each row length in a shape a **base row**. Call any
remaining copies **repeats**. Make this choice separately on each side.
For example, $(3,2,2,1)$ has base rows $(3,2,1)$ and one repeat of length
$2$.

**Grow.** Lengthen every base row by one, add a fresh row of length one on
each side, and leave every repeat at its old length. Sort the rows again.
For example, $(3,2,2,1)$ becomes $(4,3,2,2,1)$.

Why does every repeat still match a base row? If a length $m$ is repeated,
every smaller positive length must already occur on that side. Otherwise
one could replace a repeat by the missing shorter row and score an extra
point using at most $q$ squares. So a repeat of length $m>1$ matches the
lengthened base row of length $m-1$. A repeat of length one matches the new
singleton.

The map raises the score from $r$ to $r+2$ and increases the size to
$q'=q+r+2$. This is precisely the change from $k$ to $k+1$ in either
family. The formula for $w$ gives

$$
w(r+2)=w(r)+r+2,\qquad w(r+3)=w(r+1)+r+3.
$$

In particular $w(r+2)\le q'$ and $q'+1<w(r+3)$. Thus $r+2$ is the best
score at $q'$, with room for one more square before the next score is
possible.

**Shrink.** In a best pair at $q'$, each side must contain a row of length
one. Otherwise adding it would beat the score with $q'+1$ squares.
Also, next to every repeated length $m$ on a side there must be a length
$m+1$ on that side. Otherwise lengthening a repeat would beat the score
with $q'+1$ squares. Remove one base row of length one on each side,
shorten all remaining base rows by one, and keep the repeats unchanged.
Every repeat still matches a base row. This reverses growth, so growth
is a bijection.

**Moves.** These same operations work for pairs of size $q-1$ and score
$r$ and their counterparts of size $q'-1$ and score $r+2$ whenever such
pairs exist. The inequalities used above are upper bounds on size and
remain valid at the smaller sizes.

A one-square deletion preserving the score has exactly two forms.

* A base row shrinks to a new, positive length. The repeats stay fixed.
  After growth the same change takes place one length higher. In reverse,
  the new length cannot be one, since one is already present on that side.
* A repeat shrinks to an existing length or disappears at length one.
  The base rows stay fixed. Exactly the same change to the repeats works
  before and after growth.

In each case the new pair is determined by its base rows and repeats.
Hence a deletion preserving the score corresponds in both directions to
a deletion preserving the score. Two vertices share a common predecessor
of score $r$ if and only if their images share one of score $r+2$.
This proves that all the edges of this kind persist.

## 3. Count the exceptions by looking at the union

Suppose the intersection scores $r-1$. Restoring **either** of the two
missing squares creates a new row length without eliminating an old one.
If the squares lie in the same shape they create different lengths,
since different addable corners are in rows of different lengths. Neither
addition removes the last copy of its old length, and the two old lengths
are distinct. Hence restoring **both** raises the score to $r+1$.

This forces $q+1\ge w(r+1)$. But $q<w(r+1)$, so equality holds. The union
must be a pair of balanced, unmodified staircases. This happens only at
$k=h+1$ in the square family or $k=h$ in the product family.

Conversely, start with any such ordered pair of staircases of score $r+1$.
Deleting any one corner gives a vertex of score $r$. Two different choices
give adjacent vertices. Their intersection is the result of deleting both
corners. In different shapes this costs two points. In one shape this also
costs two points unless the original row lengths are consecutive. For
consecutive lengths $i+1$ and $i$, the longer row becomes the missing row
of length $i$, so only one point is lost.

Both staircases are nonempty in these boundary cases. Among the $r+1$
corners there are exactly $r-1$ consecutive pairs within a shape. Each
union therefore contributes

$$
\binom{r+1}{2}-(r-1)
$$

extra edges, with no double counting because the two endpoints determine
their union.

* **Square.** Here $k=h+1$ and $r=2h+1$. There is one ordered pair
  $(\delta_{h+1},\delta_{h+1})$. It gives
  $\binom{2h+2}{2}-2h=2h^2+h+1$ extra edges.
* **Product.** Here $k=h\ge1$ and $r=2h$. There are two orders of
  $\delta_h,\delta_{h+1}$. They give
  $2\bigl(\binom{2h+1}{2}-(2h-1)\bigr)=4h^2-2h+2$ extra edges.

The remaining edges are precisely the ones already matched by growth.
This proves both stabilization statements and both edge counts. $\square$

## More than two shapes

The same proof applies to any positive number of ordered shapes. The
[general argument and the example with three shapes](MANY.md) include the
cases where empty shapes change the count of consecutive pairs.

## Reproducibility

The argument works for all the stated integers and requires no computation.
[The independent check](check.py) enumerates integer partitions by row
length, builds edges from actual corner deletions, and compares those edges
to the conjectured counts and the paper’s staircase labels. For small
sizes it also enumerates every pair and checks adjacency directly using
sets of cells. The [formal proof](Staircases.lean) verifies the general
argument in Lean 4. [Build instructions](README.md) are included.
