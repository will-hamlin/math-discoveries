# Lean proofs for Question 6.3

[Main argument](../results/induced-zykov/PROOF.md) · [Flow and rounding](../results/induced-zykov/FLOW.md) · [Audit](Audit.lean)

The theorem [`columns`](Zykov/Columns.lean) constructs the requested graph for all normalized parameters with at least three parts, except when the order is one below the covering bound. This includes the degree, independence bound, part sizes and every adjacency inside the selected vertices. See [the definitions](Zykov/Problem.lean) for the precise conclusion. The necessary conditions and exceptional families are still covered by the written proof.

## Build

Install [Elan](https://github.com/leanprover/elan). From this directory run

```sh
lake exe cache get Mathlib.Algebra.Order.BigOperators.Group.Finset Mathlib.Algebra.BigOperators.Ring.Finset Mathlib.Data.Fintype.Card Mathlib.Data.Fintype.BigOperators Mathlib.Data.Int.Basic Mathlib.Tactic.Linarith Mathlib.Tactic.Ring Mathlib.Tactic.GCongr Mathlib.Tactic.Positivity
lake build Zykov
lake env lean Audit.lean
```

The project pins Lean and mathlib to v4.33.1. The first command downloads the imported mathlib modules and their dependencies. A full `lake exe cache get` works too. The audit prints each listed theorem’s axiom dependencies. The expected set is a subset of `propext`, `Classical.choice` and `Quot.sound`.

## What the theorems check

A [matrix](Zykov/Basic.lean) is an integer-valued function of two indices. A [mask](Zykov/Trails.lean) is symmetric, zero on the diagonal and has entries between zero and one. It is precisely the adjacency matrix of a simple graph.

| Theorem | Meaning |
| --- | --- |
| [`transport`](Zykov/Transport.lean) | Equal totals and all directed cut inequalities give an integer matrix with the prescribed margins and capacity bounds. |
| [`cuts_of_covered`](Zykov/Cuts.lean) | The one-set inequality in the note suffices for all cuts of the double cover. |
| [`cuts_of_hall`](Zykov/Hall.lean) | If each allowed pair can carry the smaller demand, weighted Hall inequalities on independent sets suffice. |
| [`integral_factor`](Zykov/Factor.lean) | With a clique meeting every allowed pair, even total demand suffices to round the two directed loads to symmetric integer counts. |
| [`distribute`](Zykov/Distribute.lean) | Valid integer counts with integral cell averages give a simple graph with exactly those counts and degrees. |
| [`low_endpoint`](Zykov/Low.lean) | Weighted matching inequalities handle the sparse endpoint, including a lone short column. |
| [`dense_endpoint`](Zykov/Dense.lean) | All cuts hold at the dense endpoint, for equal or unequal row totals. |
| [`columns`](Zykov/Columns.lean) | Interpolation and integer realization give the required graph on the original vertex type. |

The formalization proves transportation by induction on capacity. It [minimizes the number of fractional edges](Zykov/Optimal.lean), [pairs odd circuits](Zykov/Rounding.lean), then [allocates distinct vertex pairs](Zykov/Allocate.lean) and balances degrees by minimizing their sum of squares. These proofs are independent of the Python generator.
