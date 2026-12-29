# Draw one line

[Puzzle](puzzle.png) · [Answer](answer.png) · [Illustrated note](note.pdf) · [Hand solution and construction](PROOF.md) · [Tree bound](TREES.md) · [Search record](../tree-values/STATUS.md)

There are three coins beside six dots. You add one line, then **your
opponent goes first**. Which of the ten lines lets you win?

![The five existing lines are AB, AC, AD, CE and DF. Three coins lie beside them.](puzzle.png)

On a turn take any positive number of coins **or** mark dots. The
first dot move marks just one dot. Later you may mark one or more
vacant dots, each next to a dot marked before this turn. Either
player's marks count. Whoever moves last wins.

## Why this board

The number of coins a blank board balances equals its Sprague–Grundy
value. Among connected simple graphs, three is the smallest value for
which allowing cycles saves dots. It takes six with a cycle, seven
on a tree. There is only one six-dot shape with a single cycle that
works. These minimum-size statements are separate finite computations.

The [solution](PROOF.md) includes all ten choices, a hand calculation
for the winning line, and the best replies to all nine first moves.
With four or more coins, no line works.

## Two general results

* Every positive value $k$ occurs on a graph with a universal vertex
  and at most $310k$ vertices. At least $k$ vertices are necessary.
  This gives the order of growth of the minimum. The constant 310 is
  an upper bound.
* All trees of value $k$ need at least $(6L-73)k+12$ vertices, where
  $L=\lfloor\log_2 k\rfloor$. For $k\ge2^{64}$ the saving with cycles
  is at least $k+12$ vertices. An adjustable cutoff gives a lower
  bound of order $k\log k\log\log k$ on trees of any diameter.

These are our questions about the game introduced by
[Oginuma and Shinoda](https://arxiv.org/pdf/2612.31793v1#page=12).
Their §6 points to the problem of computing game values.
The [companion result](../tree-values/) gives an explicit tree for
every value. No claim of historical priority or external review.

## Reproduce

Keep the sibling directory `tree-values`. Use Python 3.10 or newer
with the standard library. Only the last command needs Lean.

```sh
python -B puzzle.py --line EF --dots A --coins 3
python -B puzzle.py --line EF --coins 1
python -B build.py 1000000 --opening 999999
python -B build.py 18446744073709551616 --edge 0 58
python -B verify.py --full
python -B replay.py --recheck --negative
```

The [puzzle solver](puzzle.py) lists all winning continuations on any
given position. The [graph builder](build.py) stores the block layout
without listing the edges. At $k=10^6$ this particular construction
has 294,168,218 vertices. Vertex 1,032,769 leaves score 999,999.
The bound leaves room for smaller examples.

[The tests](verify.py) compare set-based play with bit masks, check
all 640 entries of the Lean certificate, and play 4,480 board and coin
positions directly, including unreachable mark sets. The full run
tests 996 connected shapes through seven vertices and independently
all 27,476 connected labeled graphs through six. It checks block
parameters at every width transition through 32,768, including cases
where the padding vertex is needed. It checks the codewords through
length 256, samples whole blocks, and verifies the arithmetic in the
tree argument.

[The replay](replay.py) builds 42 modules from source with Lean 4.33.1
and Std in a temporary directory. It checks [90 axiom reports](lean/Audit.lean)
and reruns the kernel checker. The negative test corrupts one of the
multiplication tables and requires its rejection. The puzzle theorem,
the existence and size of the constructed graphs, the finite tree
inequalities and the explicit comparison are formalized. The graph
census, sample Python outputs and asymptotic simplification have the
separate checks or paper arguments described above.
