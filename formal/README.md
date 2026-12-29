# A formal answer to Galvin and Marmorino’s Question 6.3

[Main theorem](Zykov/Question.lean) · [Original question](https://arxiv.org/pdf/2410.19959v1#page=28) · [Written proof](../results/induced-zykov/PROOF.md) · [Illustrated note](../results/induced-zykov/note.pdf) · [Audit](Audit.lean)

**Yes.** The conclusion is an induced subgraph isomorphic to the complement of a Turán graph. In the following statement, every mathematical definition comes from Lean or mathlib.

```lean
open SimpleGraph
open scoped Classical

theorem galvin_marmorino (n d a : ℕ)
    (feasible_input : ∃ G : SimpleGraph (Fin n), G.IsRegularOfDegree d ∧ G.indepNum ≤ a) :
    let s := min (n/2) (n-d)
    ∃ H : SimpleGraph (Fin n), H.IsRegularOfDegree d ∧ H.indepNum ≤ a ∧
      ∃ S : Finset (Fin n), S.card = s ∧
        Nonempty (H.induce (S : Set (Fin n)) ≃g (turanGraph s a)ᶜ)
```

The input and output graphs may be different. At order zero the target is empty. Otherwise the target has $`s`$ vertices, with $`s=\lfloor n/2\rfloor`$ when $`d\le n/2`$ and $`s=n-d`$ when $`d\ge n/2`$. In [mathlib’s Turán graph](https://github.com/leanprover-community/mathlib4/blob/v4.33.1/Mathlib/Combinatorics/SimpleGraph/Extremal/Turan.lean#L62-L66), two vertices are adjacent exactly when their indices have different residues modulo $`a`$. In its complement each residue class is a clique. Their sizes differ by at most one. Isomorphism of the **induced** graph checks edges and nonedges.

The same file proves [`graph_criteria`](Zykov/Question.lean), a numerical characterization of feasible triples for $`1\le d<n`$ and $`1\le a\le s`$. The [matrix statement](Zykov/Main.lean) also gives equality of the constructed graph’s independence number with $`a`$ in that range.

## Build and audit

Install [Elan](https://github.com/leanprover/elan). From this directory run

```sh
lake exe cache get Mathlib.Combinatorics.SimpleGraph.Extremal.Turan Mathlib.Algebra.Order.BigOperators.Group.Finset Mathlib.Algebra.BigOperators.Ring.Finset Mathlib.Data.Fintype.Card Mathlib.Data.Fintype.BigOperators Mathlib.Data.Int.Basic Mathlib.Tactic.Linarith Mathlib.Tactic.Ring Mathlib.Tactic.GCongr Mathlib.Tactic.Positivity
lake build Zykov
lake env lean Audit.lean
```

The [toolchain](lean-toolchain) and [manifest](lake-manifest.json) pin Lean and mathlib to v4.33.1. The first command downloads the imported mathlib modules and their dependencies. A full `lake exe cache get` works too. The [audit](Audit.lean) prints each named theorem’s axiom dependencies. The expected set is a subset of `propext`, `Classical.choice` and `Quot.sound`. After fetching the cache, `python -B verify.py --zykov` from the repository root builds this project and enforces that check.

For an additional check after the build, run the following command from this directory.

```sh
lake env leanchecker --fresh --verbose Zykov
```

This replays the project and its imports in a fresh Lean kernel environment. It can take several minutes. The axiom audit above checks the assumptions used by each theorem separately.

## Where to inspect the proof

| Question | Proof |
| --- | --- |
| What is the statement? | [`galvin_marmorino` and `graph_criteria`](Zykov/Question.lean) use mathlib’s `SimpleGraph`, `IsRegularOfDegree`, `indepNum`, `induce` and `turanGraph`. |
| What connects the matrices to graphs? | [`Graphs.lean`](Zykov/Graphs.lean) identifies degrees and independent sets, and [`Induced.lean`](Zykov/Induced.lean) constructs the Turán-complement isomorphism from a balanced partition. |
| Why do the parameters suffice? | [`sufficient`](Zykov/Sufficient.lean) combines [the two-row construction](Zykov/Columns.lean), [complete graphs](Zykov/Union.lean), [two parts](Zykov/Two.lean) and [the pentagon with triangles](Zykov/Sufficient.lean). |
| Why are the restrictions necessary? | [`necessary`](Zykov/Necessary.lean) uses the [neighborhood count](Zykov/Neighborhoods.lean), [one-vertex-short obstruction](Zykov/Short.lean) and [triangle-free bound](Zykov/Triangle.lean). |
| How do the two degree endpoints work? | [`low_endpoint`](Zykov/Low.lean) uses [weighted Hall inequalities](Zykov/Hall.lean). [`dense_endpoint`](Zykov/Dense.lean) checks every cut using [row estimates](Zykov/Spread.lean), [one lower cell](Zykov/Singleton.lean) or [several lower cells](Zykov/Many.lean). |
| Where does integrality enter? | [`transport`](Zykov/Transport.lean) gives directed integer loads. [`integral_factor`](Zykov/Factor.lean) averages them and [pairs odd circuits](Zykov/Rounding.lean). [`distribute`](Zykov/Distribute.lean) realizes the counts on individual vertices. |

The proof has no finite search limit. Its existence argument is independent of the [executable generator](../results/induced-zykov/construct.py), whose output is checked separately.

## Randić index bounds

The same project holds the [`Cazenave`](Cazenave.lean) library, with a [counterexample to one archive entry](../results/bridge-radius/), [proofs for four rows of Cazenave’s table](../results/cazenave-table/) and [four rank counterexamples](../results/randic-rank/HUBS.md) with their [replacement bounds](Cazenave/RankReplacement.lean), [optimality statements](Cazenave/RankOptimal.lean) and [equality cases](Cazenave/RankEquality.lean). From this directory run

```sh
lake exe cache get Mathlib.Analysis.Calculus.Deriv.Inv Mathlib.Analysis.Calculus.Deriv.MeanValue Mathlib.Analysis.Calculus.Deriv.Mul Mathlib.Analysis.Calculus.Deriv.Pow Mathlib.Analysis.Complex.ExponentialBounds Mathlib.Analysis.Matrix.Spectrum Mathlib.Analysis.Real.Sqrt Mathlib.Analysis.SpecialFunctions.Exp Mathlib.Analysis.SpecialFunctions.Log.Base Mathlib.Analysis.SpecialFunctions.Log.Basic Mathlib.Analysis.SpecialFunctions.Log.Deriv Mathlib.Analysis.SpecialFunctions.Pow.Real Mathlib.Combinatorics.SimpleGraph.Basic Mathlib.Combinatorics.SimpleGraph.DegreeSum Mathlib.Combinatorics.SimpleGraph.Diam Mathlib.Combinatorics.SimpleGraph.LapMatrix Mathlib.Combinatorics.SimpleGraph.Walk.Operations Mathlib.Data.Fin.Tuple.Sort Mathlib.Data.Int.Interval Mathlib.Tactic.FieldSimp Mathlib.Tactic.GCongr Mathlib.Tactic.Linarith Mathlib.Tactic.NormNum Mathlib.Tactic.Positivity Mathlib.Tactic.Ring
lake build Cazenave
lake env lean CazenaveAudit.lean
```

A full `lake exe cache get` works too. The [audit](CazenaveAudit.lean) checks that each final theorem proves the statement in its question file and prints the axioms used. `python -B verify.py --cazenave` from the repository root runs the build and the audit. Some files need several GB of memory. Set `LEAN_NUM_THREADS=4` to limit how many compile at once.
