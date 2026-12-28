import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

open Finset
namespace Zykov

abbrev Mat (V : Type*) := V → V → ℤ
variable {V : Type*} [Fintype V]

def row (A : Mat V) (u : V) := ∑ v, A u v
def total (A : Mat V) := ∑ u, row A u
def sym (A : Mat V) := ∀ i j, A i j = A j i
def nonnegative (A : Mat V) := ∀ i j, 0 ≤ A i j
def hollow (A : Mat V) := ∀ i, A i i = 0
def box (A : Mat V) (s t : Finset V) := ∑ i ∈ s, ∑ j ∈ t, A i j

variable [DecidableEq V]
def unitAt (i j : V) : ℤ := if j = i then 1 else 0
def arc (u v : V) : Mat V := fun i j => unitAt u i * unitAt v j
def edge (u v : V) : Mat V := fun i j => arc u v i j + arc v u i j

@[simp] lemma sum_unitAt (u : V) : ∑ i, unitAt u i = 1 := by simp [unitAt]

@[simp] lemma row_arc (u v i : V) : row (arc u v) i = unitAt u i := by
  simp [row, arc, ← Finset.mul_sum]

@[simp] lemma row_edge (u v i : V) : row (edge u v) i = unitAt u i + unitAt v i := by
  simp [row, edge, Finset.sum_add_distrib, arc, ← Finset.mul_sum]

omit [Fintype V] in
lemma box_arc (u v : V) (s t : Finset V) :
    box (arc u v) s t = (if u ∈ s then 1 else 0) * (if v ∈ t then 1 else 0) := by
  simp [box, arc, unitAt]

omit [Fintype V] [DecidableEq V] in
lemma box_sub (A B : Mat V) (s t : Finset V) :
    box (fun i j => A i j - B i j) s t = box A s t - box B s t := by
  simp [box, Finset.sum_sub_distrib]

omit [DecidableEq V] in
lemma total_sub (A B : Mat V) :
    total (fun i j => A i j - B i j) = total A - total B := by
  simp [total, row, Finset.sum_sub_distrib]

omit [Fintype V] [DecidableEq V] in
lemma box_nonneg {A : Mat V} (h : nonnegative A) (s t : Finset V) :
    0 ≤ box A s t := sum_nonneg fun i _ => sum_nonneg fun j _ => h i j

end Zykov
