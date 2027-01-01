# The seven-cycle is the only exception

[Proof](PROOF.md) · [Lean](lean/SevenCycle.lean) · [Examples](verify.py) · [Sources and scope](STATUS.md)

Choose vertices of a graph so no two chosen vertices are adjacent. Each chosen vertex covers itself and its neighbors. Require that every edge has a covered endpoint, then insist that no chosen vertex can be dropped. Such a choice is a **minimal independent isolating set**. The graph is **well-ve-covered** when every such choice has the same size.

[Büyükçolak and Kuenzel, Conjecture 5.6](https://arxiv.org/pdf/2612.08962v1#page=20) asks whether a connected graph with this property, minimum degree three or higher, can have shortest cycle length seven.

**No. Every finite nonempty well-ve-covered graph with minimum degree at least three has a cycle of length at most six.** This also holds for well-ve-dominated graphs.

[Earlier work](STATUS.md) covers both this conjecture and the seven-cycle exception below. This entry gives another proof in Lean and checks two examples.

## Why seven matters

In fact, take any connected finite well-ve-covered graph on at least two vertices with no cycle shorter than seven. Can we choose vertices so that every vertex is covered **exactly once**?

* On the seven-cycle this is impossible. Each choice covers three vertices, and three does not divide seven. All seven minimal independent isolating sets have size two.
* In every other case it is possible. The proof shows how to move a single uncovered vertex around a seven-cycle. Every vertex that can be left uncovered this way has degree at most two, so the cycle cannot have an edge leading out of it.

[Bernardo Quintero, Theorem 1.3](https://doi.org/10.5281/zenodo.25372806) already excluded exact coverage under the minimum-degree-three hypothesis. His theorem and the classification above together give the bound. The Lean proof imports his theorem directly.

## Two test graphs

An independent search counts minimal sets by size, testing deletion of each chosen vertex directly. Both graphs are cubic with girth seven.

| Graph | Size 5 | Size 6 | Size 7 | Size 8 | Size 9 | Size 10 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| McGee | 32 | 528 | 304 | 26 | 0 | 0 |
| Coxeter | 0 | 84 | 1,912 | 924 | 56 | 84 |

The script prints an example of each size. It also checks all 1,247 connected unicyclic graphs of girth at least seven on at most 13 vertices by decorating each cycle with rooted trees up to rotation and reflection. Only the seven- and nine-cycles are well-ve-covered in that sample.

## Reproduce

For the examples run `python -B verify.py` from this directory. The formal proof uses Lean and mathlib 4.34.1. It shares [Quintero's project](https://github.com/king-tero/well-ve-covered-girth/tree/bd2afbfd9ce209f56c636f6b78f1b0f335772d41) and its definitions. Prepare that dependency once in a separate directory with Git and Elan.

~~~sh
git clone https://github.com/king-tero/well-ve-covered-girth.git
cd well-ve-covered-girth
git switch --detach bd2afbfd9ce209f56c636f6b78f1b0f335772d41
lake exe cache get Mathlib.Tactic Mathlib.Combinatorics.SimpleGraph.Girth Mathlib.Combinatorics.SimpleGraph.CycleGraph Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected Mathlib.Combinatorics.SimpleGraph.Finite Mathlib.Combinatorics.SimpleGraph.Maps Mathlib.Combinatorics.SimpleGraph.Walk.Basic
~~~

Return to this result directory and pass the location of that checkout.

~~~sh
python -B replay.py --project /path/to/well-ve-covered-girth --recheck --negative
~~~

Alternatively, set `WELL_VE_PROJECT` to its path and run `python -B verify.py --girth-seven` at the repository root.

[The checker](replay.py) checks the pinned source revision, builds the dependency, compiles the [proof](lean/SevenCycle.lean) and audits nine axiom reports. The extra switches replay the new module through `leanchecker` and require the rejection of a changed cardinality on the seven-cycle.

| Lean declaration in `SevenCycle` | Conclusion |
| --- | --- |
| `noLink` | A singleton and a pair center cannot be the only two centers at a shared vertex. |
| `darkDegree` | A vertex left uncovered by an optimal choice has degree at most two. |
| `efficient` | Minimum degree three forces an efficient dominating set at girth at least seven. |
| `exception_iff` | Without a degree restriction, the only connected exception on at least two vertices is a graph isomorphic to `cycleGraph 7`. |
| `seven_well` | The seven-cycle is well-ve-covered. |
| `girth_bound`, `conjecture_5_6`, `dominated_bound` | The general bound, the original conjecture and the corollary for well-ve-dominated graphs. |
