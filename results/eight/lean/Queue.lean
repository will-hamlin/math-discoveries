import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Ring

/-!
Two histories with the same phase retain at least as many common appointments
after one step. The increase is strict if a smaller choice already booked
the other choice. Only the comparison of actually selected values is needed.
-/

namespace Mex

structure Stream (m p : ℕ) where
  bit : ℕ → ℕ → Prop
  pick : ℕ → ℕ
  period_pos : 0 < p
  width_pos : 0 < m
  cap : ∀ t, pick t ≤ m
  zero : ∀ t, bit t 0 ↔ 0 < pick t
  bound : ∀ t x, bit t x → x < m
  vacant : ∀ t, ¬ bit t (pick t)
  smaller : ∀ t s, t % p = s % p → pick s < pick t → bit t (pick s)
  step : ∀ t i, bit (t+1) i ↔ bit t (i+1) ∨ i+1 = pick t

namespace Stream
open Finset
open scoped Classical
noncomputable section
variable {m p t u v x : ℕ} (a : Stream m p)

theorem covered (t : ℕ) : a.bit t 0 ∨ 0 = a.pick t := by
  rw [a.zero]; omega

def clean (t u : ℕ) := a.pick t < a.pick u → ¬ a.bit t (a.pick u)

def good (P : ℕ → Prop) :=
  ∀ t, P t → ∀ u, P u → t % p = u % p → a.clean t u

def same (t u : ℕ) := (range m).filter (fun x => a.bit t x ∧ a.bit u x)

theorem mem_same : x ∈ a.same t u ↔ a.bit t x ∧ a.bit u x := by
  simp only [same,mem_filter,mem_range]
  exact ⟨fun h => h.2, fun h => ⟨a.bound _ _ h.1,h⟩⟩

def shared (t u : ℕ) := (a.same t u).card

theorem shared_le (t u : ℕ) : a.shared t u ≤ m :=
  (card_le_card (filter_subset _ _)).trans (le_of_eq (card_range m))

theorem shared_symm (t u : ℕ) : a.shared t u = a.shared u t := by
  have e : a.same t u = a.same u t := by
    ext
    rw [mem_same,mem_same,and_comm]
  rw [shared,e,shared]

/-- Include the two picks before deleting the common zero of the expanded sets. -/
def expanded (t u : ℕ) :=
  insert 0 ((a.same (t+1) (u+1)).image Nat.succ)

theorem mem_expanded : x ∈ a.expanded t u ↔
    (a.bit t x ∨ x = a.pick t) ∧ (a.bit u x ∨ x = a.pick u) := by
  cases x with
  | zero => exact iff_of_true (mem_insert_self _ _) ⟨a.covered t,a.covered u⟩
  | succ x =>
    simp only [expanded,mem_insert,Nat.succ_ne_zero,false_or,mem_image,Nat.succ.injEq,
      exists_eq_right,mem_same,step]

theorem expanded_card (t u : ℕ) : (a.expanded t u).card = a.shared (t+1) (u+1) + 1 := by
  rw [expanded,card_insert_of_notMem (by simp),card_image_of_injective _ Nat.succ_injective]
  rfl

def addFirst (t u : ℕ) := insert (min (a.pick t) (a.pick u)) (a.same t u)

theorem first_card (t u : ℕ) : (a.addFirst t u).card = a.shared t u + 1 := by
  unfold addFirst shared
  rw [card_insert_of_notMem]
  rw [mem_same]
  rcases le_total (a.pick t) (a.pick u) with h | h
  · rw [min_eq_left h]
    exact fun w => a.vacant _ w.1
  · rw [min_eq_right h]
    exact fun w => a.vacant _ w.2

theorem first_sub (phase : t % p = u % p) : a.addFirst t u ⊆ a.expanded t u := by
  intro y hy
  rw [mem_expanded]
  rcases mem_insert.mp hy with e | h
  · subst y
    rcases lt_trichotomy (a.pick t) (a.pick u) with lt | eq | gt
    · rw [min_eq_left lt.le]
      exact ⟨.inr rfl,.inl (a.smaller _ _ phase.symm lt)⟩
    · rw [eq,min_self]
      exact ⟨.inr rfl,.inr rfl⟩
    · rw [min_eq_right gt.le]
      exact ⟨.inl (a.smaller _ _ phase gt),.inr rfl⟩
  · obtain ⟨b,c⟩ := a.mem_same.mp h
    exact ⟨.inl b,.inl c⟩

theorem grow (phase : t % p = u % p) : a.shared t u ≤ a.shared (t+1) (u+1) := by
  have h := card_le_card (a.first_sub phase)
  rw [first_card,expanded_card] at h
  omega

theorem clean_of_eq (phase : t % p = u % p)
    (eq : a.shared t u = a.shared (t+1) (u+1)) : a.clean t u := by
  intro lt h
  have e := eq_of_subset_of_card_le (a.first_sub phase)
    (by rw [expanded_card,first_card,eq])
  have x : a.pick u ∈ a.expanded t u := a.mem_expanded.mpr ⟨.inl h,.inr rfl⟩
  rw [← e,addFirst,min_eq_left lt.le] at x
  rcases mem_insert.mp x with j | j
  · omega
  · exact a.vacant u (a.mem_same.mp j).2

end
end Stream
end Mex
