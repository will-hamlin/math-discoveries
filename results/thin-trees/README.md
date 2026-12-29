# Seven moves, seven answers

[Puzzle](puzzle.png) · [Answer](answer.png) · [Doubling](doubling.png) · [The 16-dot tree](sixteen.png) · [Illustrated note](note.pdf) · [Proof](PROOF.md) · [Prior work](STATUS.md)

The center is already marked. Three arms have one, two and four
empty dots. Five coins sit alongside. Take any positive number of
coins, **or** advance one step on each of one or more arms. Last
move wins. Which move wins?

![The center is marked. A is one dot long, B two and C four. There are five coins.](puzzle.png)

## The surprise

There are seven ways to play dots. Every one wins for a different
number of coins from zero to six. Add a fourth arm of length eight
and the fifteen choices cover zero to fourteen. This works for
any number of arms, always doubling the length of the last one.

[The proof](PROOF.md#3-adding-a-chain) uses a general rule. Attach a
chain to any game whose longest play has length $h$. Each turn play
the game, advance one step on the chain, or both. From chain length
$h$ onward the values alternate between $2g$ and $2g+1$, where $g$
is the original game value. The threshold is sharp.

On an untouched LinkStones board of maximum degree three, the
possible values are exactly 0 through 8, even restricted to trees.
There is only one tree of value eight among the 32,508 tree shapes
on at most 16 vertices. It has 16 vertices. This last minimum and
uniqueness result comes from two independent computations.

## Reproduce

Keep [tree-values](../tree-values/) alongside this directory. Run
the following commands here with Python 3.10 or newer. The last
also uses Lean 4.33.1 and Std.

```sh
python -B arms.py 3 --coins 5
python -B arms.py 4
python -B arms.py --left 1 1 3 --coins 5
python -B arms.py --theorem 20
python -B verify.py --full
python -B replay.py --negative --recheck
```

[The calculator](arms.py) solves up to six arms by direct recurrence.
Use `--left` to continue with any remaining lengths from shortest
original arm to longest. The `--theorem` option reports the count
without enumerating the game.

[The checks](verify.py) compare literal minimax on 4,896 arm and
coin positions, the hand table, the general pair rule on all 33,867
ordered game graphs on one to six vertices with moves only to
lower labels, and all 1,256 entries across the ten Lean certificates.

[The replay](replay.py) builds from source in a temporary folder,
checks [53 axiom reports](lean/Audit.lean), reruns the kernel checker
and rejects a deliberately incorrect reply to the five-coin puzzle.
The data in each Lean book consist of groups of four 20-bit slots,
addressed by the occupied mask modulo the number of groups. A
nonzero slot is 16 times a mask plus its score. [The checker](lean/Certificate.lean)
proves every used slot by mex, requiring all successor slots and
checking the correspondence with the graph definition. It relies on
no assumptions about the code that generated the data.

## Verify the census

[The table](census.txt) has two rows per size. The first counts all
tree shapes, the second only those of maximum degree at most three.
Each row starts with the size followed by counts for values 0 to 8.
The first sizes for those nine values are **2, 1, 5, 7, 9, 9, 11, 14,
16** in both classes.

* [Python](census.py) generates rooted branches recursively in sorted
  order. It chooses a centroid, so no component after deleting it
  contains more than half the tree. Such a vertex exists by walking
  into a too-large component until there is none. Two centroids
  occur only at the ends of an edge splitting the tree into equal
  halves. In that case compare the two rooted halves and keep one
  ordering. The [forest solver](../tree-values/forest.py) tries all
  possible opening roots. A move replaces some of the available
  roots by their children.
* [C++](direct.cpp) attaches one leaf in all possible ways to every
  smaller tree. Deleting a leaf proves coverage. It deduplicates by
  taking the least balanced-parenthesis code over all possible roots,
  sorting the children within each rooted code. The score solver
  uses occupied bit sets on each actual graph. Its run covered
  40,211,036 marked positions and 1,863,698,648 post-opening moves.

To rerun both censuses with a C++20 compiler, choose the executable
name appropriate to your platform.

```sh
c++ -std=c++20 -O3 direct.cpp -o direct
python -B verify.py --full --direct ./direct
```

The minimum orders and uniqueness in the census are computational.
The upper bound for every degree, all nine witnesses and the
doubling-arm puzzle are formalized in Lean. No priority claim or
external review is implied.
