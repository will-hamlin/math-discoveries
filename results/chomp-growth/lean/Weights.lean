import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Order.Interval.Finset.Nat
import Minima

/-! Shifted rational weights. All sums in this proof are finite. -/

namespace Chomp.Scale
open Finset
open scoped Classical

noncomputable section

def height (k t : ℕ) : ℚ := (t : ℚ) + k
def mass (k t : ℕ) : ℚ := 1 / height k t
def w (k t : ℕ) : ℚ := mass k t - mass k (t + 1)
def L (k n : ℕ) := ∑ t ∈ range n, mass k t
def X (k n : ℕ) := ∑ t ∈ range n, mass k (D t)
def C : ℚ := 1621 / 1000
def beta : ℚ := 621 / 1621

variable {k : ℕ}

theorem hpos (h : 0 < k) (t : ℕ) : 0 < height k t := by
  unfold height
  positivity

theorem hmono {t u : ℕ} (h : t ≤ u) : height k t ≤ height k u := by
  unfold height
  exact add_le_add_left (Nat.cast_le.mpr h) _

theorem hsucc (k t : ℕ) : height k (t+1) = height k t + 1 := by
  unfold height
  push_cast
  ring

theorem mpos (h : 0 < k) (t : ℕ) : 0 < mass k t :=
  one_div_pos.mpr (hpos h t)

theorem manti (h : 0 < k) {t u : ℕ} (e : t ≤ u) : mass k u ≤ mass k t :=
  one_div_le_one_div_of_le (hpos h t) (hmono e)

theorem formula (h : 0 < k) (t : ℕ) :
    w k t = 1 / (height k t * (height k t + 1)) := by
  have u := hpos h t
  unfold w mass
  rw [hsucc]
  field_simp
  ring

theorem wpos (h : 0 < k) (t : ℕ) : 0 < w k t := by
  rw [formula h]
  have := hpos h t
  positivity

theorem wanti (h : 0 < k) {t u : ℕ} (e : t ≤ u) : w k u ≤ w k t := by
  rw [formula h, formula h]
  have a : height k t ≤ height k u := hmono e
  have b := hpos h t
  have z := hpos h u
  exact one_div_le_one_div_of_le (by positivity)
    (mul_le_mul a (by linarith) (by positivity) (by positivity))

theorem weighted_age (h : 0 < k) (t : ℕ) :
    height k t * w k t ≤ mass k t := by
  rw [formula h]
  unfold mass
  have := hpos h t
  field_simp
  linarith

theorem telescope {a b : ℕ} (hab : a ≤ b) :
    ∑ t ∈ Ico a b, w k t = mass k a - mass k b := by
  have e := sum_Ico_sub (f := mass k) hab
  unfold w
  rw [sum_sub_distrib] at e ⊢
  linarith

theorem mass_budget (h : 0 < k) (n : ℕ) : (k:ℚ) * ∑ t ∈ range n, w k t ≤ 1 := by
  have e := sum_range_sub (mass k) n
  have a : ∑ t ∈ range n, w k t = mass k 0 - mass k n := by
    unfold w
    rw [sum_sub_distrib] at e ⊢
    linarith
  have b : (k:ℚ) * mass k 0 = 1 := by
    simp only [mass, height, Nat.cast_zero, zero_add]
    have hp : (0:ℚ) < k := by exact_mod_cast h
    field_simp
  rw [a, mul_sub, b]
  have := mpos h n
  exact sub_le_self _ (by positivity)

theorem sum_ordered {s t : Finset ℕ} {f : ℕ → ℚ}
    (eq : s.card = t.card)
    (h : ∀ i ∈ s \ t, ∀ j ∈ t \ s, f i ≤ f j) :
    ∑ i ∈ s, f i ≤ ∑ j ∈ t, f j := by
  have se : s \ (s ∩ t) = s \ t := by ext; simp
  have te : t \ (s ∩ t) = t \ s := by ext; simp
  have sz := card_sdiff_of_subset (inter_subset_left (s₁ := s) (s₂ := t))
  have tz := card_sdiff_of_subset (inter_subset_right (s₁ := s) (s₂ := t))
  rw [se] at sz
  rw [te] at tz
  have counts : (s \ t).card = (t \ s).card := by omega
  have ssum := sum_sdiff (f := f) (show s ∩ t ⊆ s from inter_subset_left)
  have tsum := sum_sdiff (f := f) (show s ∩ t ⊆ t from inter_subset_right)
  rw [se] at ssum
  rw [te] at tsum
  rw [← ssum, ← tsum]
  apply add_le_add_left
  by_cases ne : (s \ t).Nonempty
  · obtain ⟨i, hi, max⟩ := exists_max_image (s \ t) f ne
    calc
      _ ≤ ∑ _j ∈ s \ t, f i := sum_le_sum max
      _ = ∑ _j ∈ t \ s, f i := by rw [sum_const, sum_const, counts]
      _ ≤ _ := sum_le_sum (h i hi)
  have a := not_nonempty_iff_eq_empty.mp ne
  have b : t \ s = ∅ := card_eq_zero.mp (by rw [← counts, a]; rfl)
  simp [a,b]

end
end Chomp.Scale
