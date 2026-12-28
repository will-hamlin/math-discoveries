# What if we allow any number of shapes?

*An extension of [Lyudogovskiy’s two-shape problem](https://arxiv.org/pdf/2612.35794v1#page=6), developed with OpenAI Codex. [Prior work on pairs](STATUS.md) · [Search for the general case](EXTENSION-STATUS.md) · [Lean proof](Many.lean).*

**Three shapes give a smaller puzzle than the notation suggests.**
Split four squares among three labeled shapes. Each has left-aligned rows,
longest at the top. Empty shapes are allowed. Score a point for each
distinct row length in each shape. Keep the highest-scoring arrangements
and connect two if transferring one square turns one into the other.
Transfers within one shape count too. Each connection is counted once.

There are twelve best arrangements. Six have two squares in one shape
and a square in each of the others. There are three choices for that first
shape and two ways to place its two squares. The other six have an L of
three squares in one shape, one square in a second shape and an empty
third shape.

At four squares the first six are all connected to each other. Each L
can also move either of its two tips to the empty shape, giving two
connections into the first group. It can move its single, separate square into the
empty shape, giving one connection to another L arrangement. This makes
$15+12+3=30$ connections in all.

At ten squares there are still twelve best arrangements. Only the first
fifteen connections survive. At $19,31,46,\ldots$ the same six arrangements
grow together and the other six remain isolated. Here is why.

## The rule

Allow $d\ge1$ labeled shapes. Write $H_d(q)$ for the graph of best
arrangements of $q\ge0$ squares, and $e_d(q)$ for its edge count. Write
$w_d(r)$ for the fewest squares needed for score $r$. With
$r=ad+b$, $0\le b<d$, and $T_a=a(a+1)/2$, we have

$$
w_d(r)=dT_a+(a+1)b.
$$

Find $r$ from $w_d(r)\le q<w_d(r+1)$. Set $q'=q+r+d$ and $N=r+1$.

**Theorem.** The best scores at $q,q'$ are $r,r+d$, respectively. The
growth rule below matches their vertices one-to-one. Every edge at $q'$
comes from an edge at $q$.

* If $q+1<w_d(N)$ the graphs are isomorphic.
* If $q+1=w_d(N)$ the exact number of lost connections is

$$
e_d(q)-e_d(q')
=\binom{d}{N\bmod d}\left(\binom{N}{2}-\max(0,N-d)\right).
$$

At $q'$ and at every later step of the same growth process, the first
case applies. For three shapes and four squares we have $r=3$, $N=4$.
The loss is $\binom31(\binom42-1)=15$, as promised.

## Proof

**Cheapest shapes.** A shape with $a$ different lengths costs at least
$T_a$ squares. Only the staircase $(a,a-1,\ldots,1)$ attains that bound.
If two scores differ by at least two, lowering the larger by one and
raising the smaller by one saves squares. Consequently the cheapest
tuples have $b$ staircases of height $a+1$ and $d-b$ of height $a$.
This proves the formula for $w_d$. For $r>0$, spend any surplus on a
repeat of length one, as often as needed. If $r=0$ then $q=0$. In either
case the bound on $q$ gives exactly the stated top score. Also

$$
w_d(r+d)=w_d(r)+r+d,\qquad
w_d(N+d)=w_d(N)+N+d.
$$

In particular $w_d(r+d)\le q'$ and $q'+1<w_d(N+d)$.

**Match the arrangements.** In each shape mark one row of every distinct
length. Lengthen every marked row by one, add a marked row of length one,
leave all repeats alone and sort. This adds $r+d$ squares.

If $m$ is repeated, every smaller positive length was already present in
that shape. Otherwise replace a repeat by a missing shorter length to
score $r+1$ with fewer than $w_d(r+1)$ squares. Thus each repeat still
matches a marked row after growth and the new score is $r+d$.

Conversely, at $q'$ each shape contains a row of length one and each
repeated length $m$ has a successor $m+1$ in its shape. If either failed,
one more square would suffice for the next score, contradicting the
strict inequality at $q'$. Remove one singleton row in each shape and
shorten one row of each other length by one. Every repeat still has a
match. This is the inverse.

**Match the connections.** The common squares of two connected tuples
form a tuple of size $q-1$ and score $r$ or $r-1$. A corner deletion can
cost at most one point, and the size excludes any higher score.
The same growth and inverse rules apply to common tuples with unchanged
score, since all the upper size bounds still hold one square lower.

A deletion preserving the score either shortens a marked row to a
previously absent positive length, or shortens a repeat to a length
already present, possibly removing a repeat of length one. In the first
case the same exchange takes place one length higher after growth.
It reverses since length one is already present in every grown shape.
In the second case the marked rows stay fixed and the same change to
the repeats works in both directions. This matches all connections
whose intersection has unchanged score.

**Count the remaining connections.** If the common tuple scores $r-1$,
each of the two missing squares must create a fresh length while leaving
every old length represented. Within one shape, two different addable
corners create different lengths. If both extend existing rows, they extend
rows of different old lengths. So adding both raises the score twice.
The union has score $N$ and size $q+1$, forcing $q+1=w_d(N)$. In
particular this type of connection cannot occur at $q'$.

There are $\binom{d}{N\bmod d}$ cheapest unions, one for each choice of
the taller staircases. Each has $N$ corners. Deleting any one gives a
best tuple, and any two different choices give connected tuples. Deleting
both costs two points unless the two lengths are consecutive in one
shape. In that case the longer row replaces the shorter length, so only
one point is lost. A staircase of height $t>0$ has $t-1$ consecutive
pairs. Since $\min(N,d)$ shapes are nonempty, we exclude exactly
$N-\min(N,d)$ pairs. Each connection recovers its own union, so this
counts every lost connection exactly once. $\square$

## Checks and relation to prior work

For $d=2$ this specializes to the [two families and edge jumps](PROOF.md)
in Lyudogovskiy’s Conjecture 6.1. The two-shape case has independent
solutions by Blake Stone, Matthew Eucaristo and Infinilux. The broader
statement above is our extension. We make no claim to priority.

In [Many.lean](Many.lean), a row of length $m$ on side $s$ is the
integer $d(m-1)+s$, with $0\le s<d$. The symbol `gap` denotes $d$.
`floorCost` sums the first $r$ row costs.
`Many.GrowthLaw` states the score, isomorphism and edge-count claims.
`Many.growEquiv` and `Many.regular_grow` give the vertex bijection
and the correspondence for persistent connections.
`many_result` quantifies over all positive $d$. See
[the build instructions](README.md) for the Lean and Python checks.
