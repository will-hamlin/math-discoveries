# History

[Home](README.md) · [Catalogue](CONTENTS.md)

## 28 December 2026 — Staircases with any number of shapes

Added an [extension of Lyudogovskiy’s Conjecture 6.1](results/staircases/) to any positive number of shapes, with Lean proofs, finite checks and an illustrated note. The entry also proves the two-shape conjecture independently and credits its [earlier solutions](results/staircases/STATUS.md).

## 28 December 2026 — All openings of 8 × 8 LinkStones

Added a [complete opening map](results/linkstones/) answering a question of Oginuma and Shinoda. The entry includes the reply tables, an independent Python checker, a Lean proof and an illustrated note. The literature check found no earlier solution for this board. Priority is not claimed.

## 28 December 2026 — Question 6.3 verified in Lean

Completed the [full graph theorem and feasibility test](formal/Zykov/Question.lean). The statement uses mathlib’s graph definitions. The [construction](results/induced-zykov/PROOF.md) now uses a weighted matching argument at low degrees, and the [dense proof](results/induced-zykov/DENSE.md) covers equal and unequal row totals together.

The [illustrated proof](results/induced-zykov/note.pdf) includes a 19-vertex example and a diagram showing how to round two odd circuits. The project passed a [fresh kernel replay](formal/README.md#build-and-audit).

## 28 December 2026 — Formalizing the realization argument

Added [Lean proofs](formal/) of the cut criteria, integer transportation, half-integral rounding and the distribution of counts to simple graphs. The audit can be run with `python -B verify.py --zykov` after setting up mathlib.

## 28 December 2026 — Prescribing an induced graph

Added a [proposed solution to Galvin and Marmorino’s Question 6.3](results/induced-zykov/). The construction handles all feasible triples. The entry includes a generator, a separate certificate checker, four examples and tests of the key cut inequalities.

## 28 December 2026 — A seven-vertex counterexample

Added [the edge-insertion counterexample](results/vertex-reliability/) with an illustrated note, a proof by counting connected sets, a Lean verification of the global optimum, and an independent Python census. The date records when this collection added the result.
