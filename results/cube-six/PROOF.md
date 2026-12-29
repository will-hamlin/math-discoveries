# Which third moves win on the six-dimensional cube?

Write a vertex of the cube as a string of six bits. Two vertices are adjacent
when they differ in one bit. The distance between two vertices is the number
of differing bits. Write $N(A)$ for the union of the open neighborhoods of
the vertices in $A$. The **ball** around $c$ consists of $c$ and its six
neighbors.

**Theorem.** In [LinkStones](https://arxiv.org/pdf/2612.31793v1#page=2),
after any legal first two turns on this cube, a legal third move wins if and
only if the resulting occupied set is a ball together with one vertex at
distance two from its center. In particular the first player has a winning
strategy from every starting vertex.

The finite part of this proof is a certificate. The [Python replay](verify.py)
and the [Lean proof](lean/Classification.lean) independently check the needed
implications. The counts below are from the Python replay.

## The opening

Complementing some coordinates takes any opening to `000000`. From that
opening the second player takes a nonempty subset of the six strings of
weight one, where weight means number of ones. Any chosen string has five
neighbors of weight two. Take one of those and every string of weight one
that the opponent left. This move is legal even if they took all six.

Permuting the coordinates now gives the same eight occupied vertices
regardless of their move. As integers these are

$$
0,1,2,3,4,8,16,32.
$$

The next player loses, as proved below. Every ball with one extra vertex
at distance two is a relabeling of this position. This proves sufficiency
and gives a winning third move for each of the 63 possible replies to zero.

## A short reduction

Given the occupied set $O$, put $B=N(O)\setminus O$ and let $W$ contain
all remaining vertices outside $O\cup B$. Thus $B$ is playable and $W$
is still hidden. A move selects a nonempty $M\subseteq B$.

A vertex in $B$ with no neighbor in $W$ is a **spare**. Its owner can win.
Imagine the spare filled with the same player still to move. If that
position loses, take the spare alone. If it wins, take the spare together
with a winning move from that position. The spare made nothing new playable,
so the combined move is legal. This argument needs no search.

Suppose there is no spare. Then $B=N(W)\setminus W$. Indeed, every playable
vertex has a hidden neighbor. And an occupied vertex cannot touch a hidden
one, since that would make it playable. Thus **one 64-bit mask for $W$
determines the position**. This equality is used only after the no-spare
condition has been checked.

A move exposes $X=W\cap N(M)$. On the next turn the hidden and playable
sets are respectively

$$
V=W\setminus X,\qquad C=(B\setminus M)\cup X.
$$

If $C$ contains a vertex outside $N(V)$, the opponent has a spare. Call
a move *clean* when this does not happen. For a clean move,

$$
M=B\setminus N(V).
$$

Each selected vertex has exposed all its hidden neighbors, and each
unselected playable vertex must still have a hidden neighbor. This proves
the equality. It also gives the only possible clean move to a proposed
target $V$. We always check that this move is nonempty, has the desired
effect and leaves no spare.

## How to check all moves

A hidden vertex with no hidden neighbor becomes a spare immediately if
exposed. A clean move therefore avoids every playable vertex touching
one of these isolated vertices. Let $A$ be what remains of $B$ after
that deletion. There are two exhaustive ways to list the clean moves.

1. Try every nonempty subset of $A$ and perform the spare test.
2. Try every nonempty subset $X$ of $W\cap N(A)$. Use the previous
   formula to recover the only possible $M$ from $V=W\setminus X$.
   Check the move and its actual result.

In the second method an actual clean move exposes at least one vertex,
since it selects a nonempty set in a position without spares. The checker
chooses whichever list has the smaller domain. If $W$ is independent,
every hidden vertex is isolated. The player to move loses because every
move gives away a spare, or there is no legal move.

## The certificate

Bit $i$ of each hexadecimal number denotes vertex $i$, with the least
significant bit for `000000`. A row asserts that whenever the hidden mask
equals the given number and there is no spare, the player to move loses.

Proceed in file order. For every clean move the opponent supplies one
nonempty, legal, clean reply. Its resulting hidden mask must be independent
or a relabeling of an **earlier** row. Coordinate permutations and
complementations preserve both the legal moves and the winner. All moves
that were not clean already give the opponent a win. Induction proves
the assertion for each row.

The [first file](positions.txt) contains 14 masks. The first ten need
only replies leaving independent sets. The total number of clean moves
checked across the fourteen rows is 68,213. The last row is
`fffefee0fee0e000`, the hidden mask of the eight occupied vertices listed
above. There are 38 hidden and 18 playable vertices. Of the $2^{18}-1$
legal moves, 235,732 give away a spare and 26,411 have a checked reply to
an earlier row.

## Why every winning move has this shape

For the converse, the [second file](additional.txt) adds 16 proved losses,
bringing the total to 30 rows and 209,907 clean moves. We now inspect the
possible third moves. Coordinate permutations identify all second turns of
the same size $k$. We use the representative that selects the units
$1,2,4,\ldots,2^{k-1}$.

| $k$ | Legal third moves | Make the shape | Give a spare | Other moves with a verified reply |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 1,023 | 10 | 295 | 718 |
| 2 | 8,191 | 11 | 4,364 | 3,816 |
| 3 | 32,767 | 12 | 24,303 | 8,452 |
| 4 | 65,535 | 14 | 57,286 | 8,235 |
| 5 | 65,535 | 15 | 59,420 | 6,100 |
| 6 | 32,767 | 15 | 26,653 | 6,099 |

The Python check enumerates every legal move in each row of this table.
For any move outside the winning shape, it checks the spare or produces
a reply leaving a proved loss. In particular, the last row classifies
every move in the [puzzle](README.md#a-puzzle-with-32767-legal-moves).
These are separate checks from the 209,907 above.

The Lean proof covers sizes one through four and six by checking replies
for every clean move outside explicit lists. Each listed move is verified
to have the stated shape. For size five, the remaining unit is a spare.
If left alone it stays a spare. Taking it alone leaves the opponent the
winning puzzle position. Taking it together with other vertices gives
exactly a successor of the size-six case, since all fifteen pairs were
already playable. The proof of [this reduction](lean/Classification.lean)
works directly with the legal-move relation.

## Counting the winning choices

If the center is the opening, the extra pair must contain at least one
of the $k$ directions already chosen. This gives $15-\binom{6-k}{2}$
possibilities, interpreting the binomial coefficient as zero when
$6-k<2$.

No vertex of weight three can be occupied by turn three. A center of
weight two would need a neighbor of weight three, so the only other
possible center is a unit $u$. Its ball contains no other unit. At most
one of the second player's stones can therefore lie outside this ball.
If $u$ was not taken on turn two, all five other units would have to
have been taken to make the five pairs containing $u$ playable. This
contradicts the limit of one outside stone.

For $k=1$ the opponent's unit can be the center with any of the other
five units as the extra. For $k=2$ either of their units can be the
center, and the other must be the extra. For larger $k$ the center
cannot shift. Distinct centers give distinct answers because two different
balls have at most two common vertices, so their union cannot fit into
eight vertices. The six counts are **10, 11, 12, 14, 15 and 15**.

## Trust and reproduction

[Game.lean](lean/Game.lean) defines moves against the occupied board
before the turn and defines the outcome by recursion on a strictly
decreasing measure. [Choices.lean](lean/Choices.lean) gives the geometric
statement. The argument uses the [spare lemma](lean/Geometry.lean),
[enumeration](lean/Hidden.lean), [symmetry](lean/Symmetry.lean), and
[batch checks](lean/Batches.lean) justified by [individual 64-bit lanes](lean/Lanes.lean).

[prepare.py](prepare.py) suggests replies. [Replay.lean](lean/Replay.lean)
turns the suggestions into proof terms. The Lean kernel checks the terms,
including coverage, legality, references and coordinate changes.
The temporary data and the discovery search are unnecessary to trust.
[Audit.lean](lean/Audit.lean) checks the conclusions against their
statements. See the [replay commands](README.md#check-it).
