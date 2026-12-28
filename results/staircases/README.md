# Where did four moves go?

**A rule for any number of shapes, extending Fedor B. Lyudogovskiy’s Conjecture 6.1**
from [*Degree Maximizers near a Staircase in the Partition Graph*](https://arxiv.org/pdf/2612.35794v1#page=6),
9 December 2026. The conjecture concerns two shapes. Blake Stone, Matthew Eucaristo
and Infinilux [solved it earlier](STATUS.md). This entry gives an independent proof
of all four parts and extends the result. The proof uses a reversible operation on rows and a count of
pairs of corners. It is elementary and has also been formalized in Lean 4.

[Illustrated proof](note.pdf) · [Plain-text proof with formulas](PROOF.md) · [Lean source](Staircases.lean) · [Literature check](STATUS.md)

![Four extra connections at three squares, and the six that persist at seven squares and beyond](staircases.png)

### An extension to any number of shapes

At four squares, three shapes have 12 best arrangements and 30 connections.
At ten squares there are still 12 best arrangements, but only 15 connections.
Those 15 then persist at 19, 31, 46, … squares. The [general proof](MANY.md)
gives the exact count for any positive number of shapes, including empty
ones. The [Lean theorem](Many.lean) proves this extension directly.
See the [separate literature check](EXTENSION-STATUS.md) for its scope.

### The idea in one example

Write a shape by listing its row lengths, longest first. To grow the
shape (3, 2, 2, 1), lengthen one copy of each different row. Leave the
second 2 alone and add a new 1. The new shape is (4, 3, 2, 2, 1).

Do this on both sides of every best pair. Growth preserves every connection
where the common squares already have the top score. The other connections
can occur only when the union of the endpoints is a cheapest possible pair
of staircases for the next score. At three squares there are four of these
extra connections. The argument counts them for every offset.

### Verify the argument

The [written argument](PROOF.md) is self-contained. To check the finite
examples, run the following from this directory in Python 3.10 or newer.

```sh
python check.py
python check.py --through 12 --levels 4
python check_many.py --sides 6 --through 28
```

The first run is a quick check. The second enumerates both families through
offset 12 at four consecutive values of k each, including the exceptional
level when there is one. It takes more memory and time. Both compare literal
cell sets for every total from 1 through 16, then compare corner deletions
with a separate implementation of the paper’s staircase labels. They test
growth, adjacency and both counts. These finite tests supplement the
all-integer proof. The third command tests the extension on 174 transitions.
It calculates the highest score independently by trying every split
of the square budget, then compares the actual graphs under growth.

### Check the general theorem in Lean

The easiest version to read or reuse is [Staircases.lean](Staircases.lean).
It uses Lean 4.33.1 and [Mathlib v4.33.1](https://github.com/leanprover-community/mathlib4/releases/tag/v4.33.1).
With [Elan and Lake](https://leanprover-community.github.io/install/project.html)
installed, the following commands in this directory fetch dependencies
and build the standalone file.

```sh
lake update
lake exe cache get
lake build Staircases
lake build Many
```

If you already have a built Mathlib for this toolchain, use the offline
checker. Supply the directory containing its `.lake` folder.

```sh
python replay.py --mathlib /path/to/mathlib4 --single --recheck
python replay.py --mathlib /path/to/mathlib4 --many --recheck
```

The separate modules provide an additional check against the saved
statement. After the Lake setup above, or after setting up the
repository’s [mathlib project](../../formal/), run

```sh
python replay.py --recheck
```

You can also give this command `--mathlib /path/to/mathlib4`. Use `--bin DIR`
to specify a Lean toolchain bin directory. The script checks that the
standalone proof matches the modules and builds in a fresh temporary
directory. The optional `--recheck` calls `leanchecker` on each module
separately. The script itself uses no network access.

In [Many.lean](Many.lean), the positive number of sides is the parameter
`gap`. The first block states `AnyNumberOfDiagrams` before the proof.
The `--many` mode checks the corresponding statement hash
`9281f5a0e9e09d28814be1e28d3b74b9ab91def314c611a945914682a0f60a75`,
builds the proof, and checks the reported axioms. Both standalone files
use the same three standard axioms.

### How the formal statement corresponds to the paper

* [Common.lean](lean/Common.lean) encodes each positive row length m by
  2(m−1) on the left and 2(m−1)+1 on the right. A multiset remembers
  repetitions. Sorting each side recovers exactly one pair of diagrams.
  The sum of the row lengths is the size. The number of distinct codes is
  the score. The chosen score is the paper’s floor of √(4q+1) minus one.
* Adding a square replaces one code by the code two higher, or starts a row
  of length one. The multiset equation forces the old row to be present
  when it is required. Shortening the last row of a given length gives a
  legal corner deletion. Two different pairs have a common one-square
  predecessor exactly when their symmetric difference has two cells.
  Edges count ordered adjacent pairs divided by two.
* [Goal.lean](lean/Goal.lean) states both isomorphisms for arbitrary pairs
  of allowed levels and both differences as equalities with addition.
  The goal and common definitions were pinned before the Lean proof was
  built. Their statement hash is
  `19d04207cb5ce016867b2648d352b73924eb3a750ca4d653d6fa8cc1441a5b5a`.
* [Rows](lean/Rows.lean) and [Covers](lean/Covers.lean) establish the
  minimum sizes, finite levels, uniqueness of the common predecessor and
  the two score-preserving deletion types. [Growth](lean/Growth.lean)
  and [Stable](lean/Stable.lean) prove the reversible correspondence.
* [Boundary](lean/Boundary.lean), [Corners](lean/Corners.lean),
  [Shapes](lean/Shapes.lean) and [Pairs](lean/Pairs.lean) classify the
  extra edges and count the choices. [Count](lean/Count.lean) converts
  that correspondence into a cardinality equality.
* [Result.lean](lean/Result.lean) proves the two families of formulas and
  the two infinite isomorphism claims. [Audit.lean](lean/Audit.lean) uses
  a [statement audit](lean/StatementAudit.lean) to check
  that `Stairs.result` proves the saved proposition directly. The only
  axioms reported for the proof are `propext`, `Classical.choice` and
  `Quot.sound`.

The problem is Lyudogovskiy’s. The proof, formalization and explanatory
materials were developed with OpenAI Codex.
Earlier solutions by [Blake Stone](https://github.com/blakestone-x/math/blob/2f60be06333cfdec262077d444660198e731ae93/Combinatorics/Lyudogovskiy-Conjecture6-1-Partition-Graph-Stabilization-Edge-Jumps-1542/paper.tex), [Matthew Eucaristo](https://github.com/Matthew-Eucaristo/math-problems/blob/4f921c39127bb347a210658e1dc5337595db5ef0/problems/partition-offsets/README.md)
and [Infinilux](https://github.com/Infinilux/xiaoti-kuangzuo/blob/ac932119ed878fefa2138e3e59c521141cb4ddc7/adjacent-math/partition-graph-staircase/paper/StaircaseStabilityConjecture.md) also establish the conjecture.
These came to light in a subsequent direct GitHub search. See
[STATUS.md](STATUS.md) for details. This is an independent solution,
without a claim of priority or peer review.

[Back to the catalogue](../../CONTENTS.md)
