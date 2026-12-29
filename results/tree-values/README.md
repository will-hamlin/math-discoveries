# One leaf, one winning dot

[Puzzle](puzzle.png) · [Answer](answer.png) · [All scores](values.png) · [Illustrated note](note.pdf) · [Proof](PROOF.md) · [Size theorem](SIZE.md) · [Prior work](STATUS.md)

**Which number can a tree be worth?** In LinkStones every
nonnegative integer occurs on a tree whose vertices all lie within
two steps of the center. Make the longest path just one edge shorter,
from four to three, and the maximum possible value drops to two.

> Mark one dot on an untouched tree. On any later turn on that tree,
> mark one or more empty dots, each next to a dot that was marked
> before this turn. You can use either player's marks. Last move wins.

Play two trees side by side, choosing exactly one each turn. On the
pair below just one of the twenty dots is a winning first move.
The same trick works at [a million openings](million.png).

![Two ten-dot trees. One tip moves from the center to the lower right branch.](puzzle.png)

## What the proofs establish

* The value is the first nonnegative integer absent from the list of
  values after a move. Two boards balance exactly when their values
  agree. The first move on each board must be a single dot.
* [The construction](lean/Witness.lean) realizes every $k\ge1$ with
  $(k+1)(k+2)/2$ vertices. An edge realizes zero.
  [Double stars](lean/Short.lean) have value at most 2.
* [Moving one leaf](lean/Puzzle.lean) gives a unique winning dot
  on each pair for every $l>k\ge3$. Lean checks the two explicit
  counts 20 and 1,000,000.
* [The lower bound](lean/Sharp.lean) for any two-layer tree of
  value $k\ge4$ is $\binom{k}{2}+2$ vertices. Exactly one shape
  attains equality, the [23-dot tree worth seven](seven.png).
  The [size proof](SIZE.md) includes a table small enough to recompute
  directly. It leaves the exact minimum for general $k$ open.
* [Two tests](PROOF.md#2-two-useful-tests) give values on graphs
  beyond trees. An available dot that unlocks nothing is free.
  The value is at least the free count and at most the vacant count.
  We give an exact criterion for the first equality and a sufficient
  condition for the second.

The authors [Oginuma and Shinoda](https://arxiv.org/pdf/2612.31793v1#page=12)
identify Sprague–Grundy values as a research direction. They give a
criterion for a winning start on trees. The threshold, constructions,
minimum-size problem and two-board puzzle here are our own questions.
See the [status record](STATUS.md) for related work and search limits.

## Reproduce

Run here with Python 3.10 or newer. The first five commands use only
the standard library.

```sh
python -B layers.py game 4 1 2
python -B layers.py game 2 1 2 3 4 5
python -B layers.py pair 998 1499
python -B layers.py census 32
python -B verify.py --full
python -B replay.py --recheck --negative
```

In `game` the first argument counts direct leaves. Each following
integer is the number of tips on one branch. In `pair` the first
integer is $k$ and the optional second is $l$. The latter command
uses the proven formula. It does not enumerate a million-dot game.

[The verifier](verify.py) checks legal moves on the paired boards
directly, all 448 entries of the finite Lean table, and agreement of
two independent tree solvers. [One](layers.py) tracks the free count
and unopened branch sizes. [The other](forest.py) reroots the tree
and plays on the resulting forests. They also generate the candidate
trees in different ways.

With `--full` the solvers agree on every type of first move in 35,471
centered tree profiles through 32 vertices. Profiles distinguish
choices of center up to symmetry. A [literal solver](literal.py)
also checks every labeled opening of each profile through size 12.
The first orders for values 0 through 7 are respectively 2, 1, 5, 7,
10, 17, 20 and 23. Value seven occurs on one profile of size 23, none
of sizes 24 through 30, four of size 31 and three of size 32. These
counts are computational results.

The same full run checks 77,442 reachable post-opening positions on
all 996 connected simple graphs through seven vertices, up to
isomorphism. Of these positions 10,105 have hidden vertices and
satisfy the upper-bound test. A further 533 reach the upper bound
despite having fewer free than hidden dots while every hidden dot
has an available neighbor.

[The proof replay](replay.py) needs Lean 4.33.1 with Std. It builds
from source in a temporary directory, checks [50 axiom reports](lean/Audit.lean),
reruns the kernel checker and requires rejection of a false puzzle
count. The [scope note](PROOF.md#5-scope-of-verification) separates
the formal statements from the elementary tree description on paper.
