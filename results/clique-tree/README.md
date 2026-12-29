# Move one door

[Puzzle](door.png) · [Answer](answer.png) · [Illustrated note](note.pdf) · [Proof](PROOF.md) · [Lean statements](lean/Audit.lean) · [Prior work](STATUS.md)

Eight rooms. Sixteen seats. The only change is where room H connects.
In one plan every opening loses. In the other, two seats win. Can you
find them?

![Two paths A to F have G attached to C. In Plan 1 room H joins D, and in Plan 2 it joins E. Each room has one blue seat and one orange seat.](door.png)

Take one seat to open. On each later turn take any nonempty set of
vacant seats that each neighbor an occupied seat **at the beginning
of your turn**. Either player's stones count. Neighbors are the other
seat in your room and the same color one door away. Last move wins.

<details>
<summary>Reveal the solution</summary>

![Plan 1 pairs B with C and D with E. Plan 2 highlights E.](answer.png)

On Plan 1 the second player wins. On Plan 2 the first player must open
in E, with either color. The scores toward E in Plan 2 are 2 from each
of D, F and H. Subtract one from the smallest positive score, giving
E a target of 1. The [Lean proof](lean/Door.lean) checks every opening.

</details>

## A pairing test for any tree

Give every room $m$ seats, each a different color, with the same colors
in every room. All seats within a room are neighbors. Doors match seats
of the same color. In graph notation the board is $T\square K_m$.

**The second player wins if and only if we can pair adjacent rooms,
each at most once, with these properties.**

1. Every path of $m$ distinct rooms contains a paired room.
2. From each paired room we can walk through $m-1$ further distinct rooms,
   all unpaired.

If the pairing exists, it is unique. At one seat per room this is exactly
the perfect matching theorem of [Oginuma and Shinoda](https://arxiv.org/pdf/2612.31793v1#page=11).
At two seats every door has a paired endpoint, and every paired room has
an unpaired neighbor. [Section 6](https://arxiv.org/pdf/2612.31793v1#page=12)
asks about extending the tree result to other graphs. This is one such
extension. We found no earlier solution to this full family in the
[sources checked](STATUS.md).

## The actual move

The [proof](PROOF.md) gives a strategy for every position. Work from
the leaves back toward an opening. Ignore zeros, subtract one from the
smallest positive incoming number, and use $m$ if none is positive.
A room is a winning start exactly when it gets 1. During play, every
winning reply leaves the same counts of occupied seats in each room.

In a straight corridor, if $n$ leaves remainder $m-1$ on division by
$m+1$, all starts lose. Otherwise count $m$ rooms from **either** end,
then every $(m+1)$st room. Those are exactly the winning rooms.
For $n<m$ there is nowhere to start that count.

## Try it

Use Python 3.10 or newer in this folder. Room numbers in the tree
functions start at 0. Seat colors are bits, so a room with both colors
taken is 3. The corridor function returns room numbers starting at 1.

```python
from rooms import tree, corridor, opening_scores, options
from matching import certificate, check

spine = [(v, v+1) for v in range(5)] + [(2, 6)]
one = tree(spine + [(3, 7)], 8)
two = tree(spine + [(4, 7)], 8)
assert check(one, 2, certificate(one, 2))
assert certificate(two, 2) is None
assert opening_scores(two, 2) == [2, 0, 0, 0, 1, 0, 2, 0]
assert options(two, 2, [0, 0, 0, 0, 1, 0, 0, 0]) == (None, 0)
assert corridor(9, 4) == [1, 4, 6, 9]
```

[rooms.py](rooms.py) finds all winning starts in linear time. For later
turns, `options` returns one winning successor and the number of winning
moves. [matching.py](matching.py) constructs the pairing and includes a
direct path-based verifier.

## Check it

```sh
python -B verify.py
python -B verify.py --full
python -B replay.py --recheck
```

The first command compares the strategy against literal move enumeration
on 121 small boards and checks all matchings for 4,830 tree and capacity
combinations. The second extends play to 244 boards, 193,904 reachable
positions and 21,061,918 legal moves. Both exercise the corridor rule
and two 100,000-room trees.

The last command builds in a fresh directory using Lean 4.33.1 and Std.
No mathlib or search certificate is needed. The [audit](lean/Audit.lean)
checks the rules and outcomes. A tree is specified by a parent array with
a root and a strictly increasing height toward it. [Reroot.lean](lean/Reroot.lean)
derives every other choice of root. [SimplePaths.lean](lean/SimplePaths.lean)
uses lists with no repeated room. The Python implementations, the runtime
analysis and the binomial count of winning turns are separate from the
formal proof.
