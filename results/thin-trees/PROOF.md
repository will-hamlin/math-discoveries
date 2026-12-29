# Seven moves, seven answers

## 1. The puzzle

Mark the center of a tree with three arms of lengths one, two and four.
Leave five coins beside it. On each turn, do one of the following.

* Pick one or more arms that still have empty dots. Mark just the next
  empty dot on **each** arm you picked.
* Take one or more coins, as many as you like.

Whoever moves last wins. This is [LinkStones](https://arxiv.org/pdf/2612.31793v1#page=12)
after the hub has been marked, with an independent Nim pile. Its graph
rule allows any nonempty subset of vacant dots adjacent to the old
occupied set. The only available dot on a nonempty arm is the next one.

**Take one step on the medium and long arms together.** No other move
wins. If A is the shortest arm, B the middle and C the longest, here
are all the possibilities.

| Arms played | Lengths left on A, B, C | Coins balanced |
|---|---|---:|
| A | 0, 2, 4 | 0 |
| AC | 0, 2, 3 | 1 |
| ABC | 0, 1, 3 | 2 |
| AB | 0, 1, 4 | 3 |
| B | 1, 1, 4 | 4 |
| **BC** | **1, 1, 3** | **5** |
| C | 1, 2, 3 | 6 |
| No dots marked this turn | 1, 2, 4 | 7 |

Each position is worth the first nonnegative number missing from the
list of numbers left by one move. This gives zero at the end and the
usual size for a pile of coins. A balanced pair of positions with equal
values loses for the next player. Any move breaks equality. The next
player can always reduce the larger value to the smaller one, by the
definition of the first missing number. Repeating this ends at two
zeros. This rule also proves why taking coins cannot work on the
first turn with five coins.

For a quick check with pencil and paper, let $(a,b,c)$ be remaining
lengths. Start with $(0,0,0)$ worth 0. A single chain alternates
between 0 and 1 since only one step can be taken. To fill one cell of
the following table, list the entries one step back on any nonempty
selection of the positive coordinates. Find the first missing number.

| $(a,b)$ and varying $c$ | 0 | 1 | 2 | 3 | 4 |
|---|---:|---:|---:|---:|---:|
| (0,0) | 0 | 1 | 0 | 1 | 0 |
| (0,1) | 1 | 2 | 3 | 2 | 3 |
| (0,2) | 0 | 3 | 0 | 1 | 0 |
| (1,0) | 1 | 2 | 3 | 2 | 3 |
| (1,1) | 2 | 3 | 4 | 5 | 4 |
| (1,2) | 3 | 4 | 1 | 6 | 7 |

For example, $(1,1,3)$ can reach $(1,1,2)$, $(0,1,3)$, $(0,1,2)$,
$(0,0,3)$ and $(0,0,2)$, up to symmetry. That gives 4, 2, 3, 1 and 0.
The first gap is 5. The [verified small table](lean/ThreeArms.lean)
uses the actual graph, with the marked hub and the coin pile.

## 2. Any number of arms

**Theorem.** Mark the hub of a tree with $d$ arms of lengths
$1,2,4,\ldots,2^{d-1}$. There are $2^d-1$ available nonempty choices
of arms. Their resulting game values are exactly $0,\ldots,2^d-2$,
each once. The original marked position has value $2^d-1$, the
largest possible with $d$ available dots, even on an arbitrary graph.

It follows that for each coin count from 0 to $2^d-2$ there is exactly
one winning move. With $2^d-1$ coins the next player loses. With more
coins, taking just the excess is the unique winning move.

We prove this by adding one arm at a time. The tool we need works for
every impartial game of bounded length.

## 3. Adding a chain

At position $x$ of a game $G$, write $g(x)$ for its value. Let $h(x)$
be any nonnegative integer that drops strictly at every move, for
example the maximum number of moves remaining. Necessarily $g(x)\le h(x)$
by induction.

Beside $x$ put a separate chain of $n$ steps. Each turn make a move
in $G$, take exactly one step on the chain, or do both. Write $f_x(n)$
for the value of the combination. This is a selective compound, so
the extra chain is played differently from the loose coins in the puzzle.

**Pair rule.** Whenever $n\ge h(x)$,

$$\{f_x(n),f_x(n+1)\}=\{2g(x),2g(x)+1\}.$$

The sequence therefore alternates from that point, with least eventual
period two. The order of the two numbers may depend on $x$.

**Proof.** Induct on $h(x)$. For a move to $y$ we have $h(y)<h(x)$.
When $n\ge h(x)$ the player can move to $y$ with the chain left at
$n$ or decreased to $n-1$. These two options supply $2g(y)$ and
$2g(y)+1$ by induction. If $n=0$ no such child exists.

The original moves supply every number below $g(x)$ and omit $g(x)$.
The paired options therefore cover every number below $2g(x)$ and
omit both $2g(x)$ and $2g(x)+1$. The one remaining kind of move, a
step on the chain alone, can hit at most one of those two gaps.
The first missing number must be one of them. This reasoning holds
also for $n+1$. A step from $n+1$ to $n$ implies different values,
proving the pair rule.

**Sharp threshold.** If $g(x)=h(x)=h$, then $f_x(n)\le h+n$ gives
$f_x(h)=2h$ and $f_x(h+1)=2h+1$. For every $n<h$ the value is
strictly below $2h$. Ordinary one-pile Nim realizes $g=h$ for every
$h$, so no earlier starting point works uniformly.

## 4. Back to the dots

Begin with a single marked hub, worth 0 and with no vacancies.
Suppose the marked tree already has $h$ vacancies and value $h$.
Append a path of $h+1$ new vertices at the hub. One turn plays on
the old board, takes the next vertex on this path, or both.
The pair rule and the sharp threshold give value $2h+1$, once again
the number of vacancies. The successive lengths are therefore
1, 2, 4, 8 and so on.

After $d$ additions the value is $2^d-1$. A position with $d$ available
dots can have at most $2^d-1$ different moves. Every number smaller than
the value must occur among the options. There is room for each of them
exactly once.

The [formal proof](lean/Powers.lean) constructs the trees, increases
the available count by one, and checks [both directions](lean/Translate.lean)
of the correspondence between graph moves and chain moves.
[Coins](lean/Coins.lean) proves uniqueness in the actual two-part game.

## 5. Blank boards of bounded degree

The first move on a blank graph marks one vertex. If each vertex has at
most $d$ neighbors, every opening score is less than $2^d$ by the same
option count. The least missing opening score is at most $2^d$.
The preceding arm construction attains the bound for **an opening score**
($2^d-1$). A blank board of value $2^d$ must offer every one of
$0,\ldots,2^d-1$ at different opening vertices.

**For $d=3$ the complete set of blank values is 0 through 8, even on
trees.** A tree attaining eight has the following neighbor pairs.

```text
0-1   1-2   2-3   2-4
0-5   5-6   5-7   7-8   8-9
0-10  10-11 11-12 12-13 12-14 14-15
```

The opening scores in vertex order from 0 through 15 are

```text
5 1 4 0 0 6 0 0 2 0 3 2 7 1 1 1
```

Thus only vertex 12 wins if you must open on this board against seven
coins. It leaves value seven for the player to move on the board alone.
The [upper bound](lean/Degree.lean) holds for any finite graph.
[Maximum](lean/Maximum.lean) checks the tree, its degree and all its
scores. [Spectrum](lean/Spectrum.lean) verifies witnesses for the entire
range. The formal definition of a tree requires simplicity, connectivity
via closure under neighbors, and a vertex of internal degree at most one
in every nonempty induced subgraph.

A separate [double census](README.md#verify-the-census) finds that
this is the **only** tree worth eight on 16 or fewer vertices, even
allowing unlimited degree. We make no assertion that the upper bound
on the blank value is sharp at every degree.
