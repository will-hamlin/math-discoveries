import Sandwich

/-! Relate the one-sided excesses of the diagonal and the counts.
All constants are independent of the shift. -/

namespace Chomp.Scale
open Finset
open scoped Classical
noncomputable section

variable {k q : ℕ} {c : ℚ}

theorem unit_gap (k q : ℕ) : height k q + 1 ≤ height k (D q) := by
  rw [← hsucc]
  exact hmono (diagonal_gt q)

theorem mass_identity (hk : 0 < k) (c : ℚ) (q : ℕ) :
    mass k q - c * mass k (D q) =
    (height k (D q) - c * height k q) / (height k q * height k (D q)) := by
  have hp := hpos hk q
  have hd := hpos hk (D q)
  unfold mass
  field_simp

theorem unit_sandwich (hk : 0 < k) (q : ℕ) :
    w k q ≤ 2 * (1/(height k q * height k (D q))) ∧
    1/(height k q * height k (D q)) ≤ w k q := by
  have hp := hpos hk q
  have hd := hpos hk (D q)
  rw [formula hk]
  constructor
  · field_simp
    linarith [twice hk q]
  · field_simp
    linarith [unit_gap k q]

theorem x_floor (hk : 0 < k) (c : ℚ) (N : ℕ) :
    L k N - c * X k N ≤ E c k N := by
  unfold L X E
  rw [mul_sum,←sum_sub_distrib]
  apply sum_le_sum
  intro q _
  rw [mass_identity hk,div_eq_mul_one_div]
  have hp := hpos hk q
  have hd := hpos hk (D q)
  exact mul_le_mul (dupper c k q) (unit_sandwich hk q).2 (by positivity) (dnn c k q)

theorem downward (k q : ℕ) (c : ℚ) (hc : c ≤ 2) :
    c * height k q - height k (D q) ≤ extra (2-c) q + k := by
  have h : 2*(q:ℚ)+1 ≤ D q + (A q:ℚ) := by exact_mod_cast row_floor q
  unfold height
  linarith only [h,eupper (2-c) q,
    mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α:=ℚ) k)]

theorem two_sided (hk : 0 < k) (hc : c ≤ 2) (q : ℕ) :
    delta c k q * w k q ≤ 2 * (mass k q - c * mass k (D q)) +
      2 * (extra (2-c) q + k) * w k q := by
  rw [mass_identity hk,div_eq_mul_one_div]
  have hp := hpos hk q
  have hd := hpos hk (D q)
  have nn : 0 ≤ extra (2-c) q + (k:ℚ) := add_nonneg (enn _ _) (by positivity)
  unfold delta
  by_cases h : 0 ≤ height k (D q) - c * height k q
  · rw [max_eq_left h]
    linarith only [mul_le_mul_of_nonneg_left (unit_sandwich hk q).1 h,
      mul_nonneg nn (wpos hk q).le]
  · rw [max_eq_right (le_of_not_ge h)]
    have u := mul_le_mul (downward k q c hc) (unit_sandwich hk q).2 (by positivity) nn
    linarith only [u]

theorem x_ceiling (hk : 0 < k) (hc : c ≤ 2) (N : ℕ) :
    E c k N ≤ 2 * (L k N - c * X k N) + 2 * Z (2-c) k N + 2 := by
  have u := sum_le_sum (s := range N) (fun q _ => two_sided hk hc q)
  simp only [mul_assoc,add_mul,sum_add_distrib, sum_sub_distrib,←mul_sum] at u
  unfold E L X Z
  linarith only [u,mass_budget hk N]

end
end Chomp.Scale
