import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Data.Multiset.Dedup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push

open scoped Classical

/- The two sides are ordered. An occurrence of 2*i represents a left row
   of length i+1. An occurrence of 2*i+1 represents a right row of length
   i+1. Rows of equal length may repeat. Sorting the rows on each side in
   decreasing order gives exactly the two Ferrers diagrams. -/
namespace Stairs

abbrev Rows := Multiset ℕ

def lengthOf (i : ℕ) := i / 2 + 1
def size (x : Rows) := (x.map lengthOf).sum
def score (x : Rows) := x.dedup.card

/-- To add a square ending at row code i, replace the row two codes lower
    on the same side, or create a new row of length 1. -/
def old (i : ℕ) : Rows := if i < 2 then 0 else {i - 2}
def adds (x y : Rows) : Prop := ∃ i : ℕ, x + {i} = y + old i

/-- Two distinct pairs are one move apart iff deleting one corner from
    each produces the same pair. The common pair need not maximize score. -/
def adjacent (x y : Rows) : Prop := x ≠ y ∧ ∃ z, adds z x ∧ adds z y

abbrev Level (q r : ℕ) := {x : Rows // size x = q ∧ score x = r}

/-- Equation (2) of the paper, using its formula for the maximum score. -/
def top (q : ℕ) := Nat.sqrt (4*q + 1) - 1
abbrev Vertex (q : ℕ) := Level q (top q)

def Isomorphic (q q' : ℕ) : Prop :=
  ∃ f : Vertex q ≃ Vertex q', ∀ x y, adjacent x.val y.val ↔ adjacent (f x).val (f y).val

/-- Each undirected edge has two orientations. -/
noncomputable def edges (q : ℕ) : ℕ :=
  Nat.card {p : Vertex q × Vertex q // adjacent p.1.val p.2.val} / 2

end Stairs

