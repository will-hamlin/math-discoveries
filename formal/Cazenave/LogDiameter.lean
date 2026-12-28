import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Certificate rules for real logarithms and rational Taylor bounds. -/

noncomputable section
namespace LogPolynomial
open Real Finset

set_option maxHeartbeats 3500000

private theorem scaledGrowth (f : ℝ → ℝ) (k : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (h : ∀ x : ℝ, a ≤ x → x ≤ b → 0 < x →
      ∃ v, HasDerivAt f v x ∧ 0 ≤ x * v - k * f x) :
    f a / a ^ k ≤ f b / b ^ k := by
  let g := fun x ↦ f x / x ^ k
  have hg : ∀ y ∈ Set.Icc a b, ∃ s, HasDerivAt g s y ∧ 0 ≤ s := by
    intro y hy
    have hp := ha.trans_le hy.1
    obtain ⟨v,hv,hs⟩ := h y hy.1 hy.2 hp
    refine ⟨_, hv.div (hasDerivAt_pow k y) (by dsimp; positivity), ?_⟩
    apply div_nonneg _ (sq_nonneg _)
    apply nonneg_of_mul_nonneg_right _ hp
    have aux := mul_nonneg hs (pow_nonneg hp.le k)
    cases k with
    | zero => simp only [Nat.cast_zero, zero_mul, pow_zero, mul_zero] at aux ⊢; linarith
    | succ n => simp only [Nat.add_sub_cancel, pow_succ] at aux ⊢; linarith
  have hm : MonotoneOn g (Set.Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
    · intro x hx
      obtain ⟨_,h',_⟩ := hg x hx
      exact h'.continuousAt.continuousWithinAt
    · intro x hx
      obtain ⟨_,h',_⟩ := hg x (interior_subset hx)
      exact h'.differentiableAt.differentiableWithinAt
    · intro x hx
      obtain ⟨_,h',hs⟩ := hg x (interior_subset hx)
      rwa [h'.deriv]
  exact hm (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab

private theorem reverseSigns {a b x y : ℝ} (h : -a / x ≤ -b / y) :
    b / y ≤ a / x := by
  rwa [neg_div, neg_div, neg_le_neg_iff] at h

private theorem exp_power {b : ℝ} {k : ℕ} (hk : 0 < k) :
    exp b = (exp (b / k)) ^ k := by
  rw [← Real.exp_nat_mul]
  have hk' : (k : ℝ) ≠ 0 := by positivity
  field_simp

private theorem taylorUpper {z b : ℝ} (hz : 0 < z) (hb : 0 ≤ b)
    (n k : ℕ) (hk : 0 < k)
    (h : z ≤ (∑ i ∈ range n, (b / k) ^ i / (i.factorial : ℝ)) ^ k) :
    log z ≤ b := by
  apply (Real.log_le_iff_le_exp hz).mpr
  rw [exp_power hk]
  refine h.trans (pow_le_pow_left₀ ?_ (Real.sum_le_exp_of_nonneg (by positivity) n) k)
  exact Finset.sum_nonneg (fun i _ ↦ by positivity)

private theorem taylorLower {z b : ℝ} (hz : 0 < z) (hb : 0 ≤ b)
    (n k : ℕ) (hn : 0 < n) (hk : 0 < k) (hb' : b / k ≤ 1)
    (h : ((∑ i ∈ range n, (b / k) ^ i / (i.factorial : ℝ)) +
      (b / k) ^ n * (n + 1 : ℝ) / ((n.factorial : ℝ) * n)) ^ k ≤ z) :
    b ≤ log z := by
  apply (Real.le_log_iff_exp_le hz).mpr
  rw [exp_power hk]
  exact (pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_bound' (by positivity) hb' hn) k).trans h

private theorem tangentUpper {x z b : ℝ} (hx : 0 < x) (hz : 0 < z)
    (h : log z ≤ b) : x * log x ≤ x * (b - 1 + x / z) := by
  have ht := Real.log_le_sub_one_of_pos (div_pos hx hz)
  rw [Real.log_div hx.ne' hz.ne'] at ht
  exact mul_le_mul_of_nonneg_left (by linarith) hx.le

private theorem tangentLower {x z b : ℝ} (hx : 0 < x) (hz : 0 < z)
    (h : b ≤ log z) : x * (b + 1) - z ≤ x * log x := by
  have ht := Real.log_le_sub_one_of_pos (div_pos hz hx)
  rw [Real.log_div hz.ne' hx.ne'] at ht
  have h' : x * (b + 1 - z / x) ≤ x * log x :=
    mul_le_mul_of_nonneg_left (by linarith) hx.le
  rwa [mul_sub, mul_div_cancel₀ _ hx.ne'] at h'

private theorem anchor0 : log (21 / 10) ≤ (371 / 500) := by
  apply taylorUpper (by norm_num) (by norm_num) 7 1 (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial]

private theorem anchor1 : log (49 / 20) ≤ (8961 / 10000) := by
  apply taylorUpper (by norm_num) (by norm_num) 8 1 (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial]

private theorem anchor2 : log (14 / 5) ≤ (10297 / 10000) := by
  apply taylorUpper (by norm_num) (by norm_num) 6 2 (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial]

private theorem piece0Base (x : ℝ) (ha : (7 / 5) ≤ x) (hb : x ≤ (21 / 10)) :
    (0 : ℝ) * log x ≤ ((-6 / 5) + 2 * x + (-3 / 5) * x ^ 2) := by
  have hx : 0 < x := lt_of_lt_of_le (by norm_num : (0:ℝ) < (7 / 5)) ha
  have minor : 0 ≤ x * ((-6 / 5) + 2 * x + (-3 / 5) * x ^ 2) := by
    rw [show x * ((-6 / 5) + 2 * x + (-3 / 5) * x ^ 2) =
      (424 / 245) * ((21 / 10) - x) ^ 3 +
      (244 / 35) * (x - (7 / 5)) ^ 1 * ((21 / 10) - x) ^ 2 +
      (1962 / 245) * (x - (7 / 5)) ^ 2 * ((21 / 10) - x) ^ 1 +
      (531 / 245) * (x - (7 / 5)) ^ 3 by ring]
    have hxa : 0 ≤ x - (7 / 5) := sub_nonneg.mpr ha
    have hbx : 0 ≤ (21 / 10) - x := sub_nonneg.mpr hb
    positivity
  apply le_of_mul_le_mul_left _ hx
  linarith only [minor]

private theorem piece0 (x : ℝ) (ha : (7 / 5) ≤ x) (hb : x ≤ (21 / 10)) :
    (2 * x) * log x < ((-6 / 5) + (207 / 250) * x + (3 / 5) * x ^ 2) := by
  have hx : 0 < x := lt_of_lt_of_le (by norm_num : (0:ℝ) < (7 / 5)) ha
  have hp : (0:ℝ) < (21 / 10) := by norm_num
  have he : 0 < ((-6 / 5) + (207 / 250) * (21 / 10) + (3 / 5) * (21 / 10) ^ 2) - (2 * (21 / 10)) * log (21 / 10) := by
    linarith only [anchor0]
  have hg := scaledGrowth (fun y ↦ -(((-6 / 5) + (207 / 250) * y + (3 / 5) * y ^ 2) - (2 * y) * log y)) 1 hx hb (by
    intro y yl yr yp
    refine ⟨_, ((((hasDerivAt_const y ((-6 / 5) : ℝ)).add ((hasDerivAt_const y ((207 / 250) : ℝ)).mul (hasDerivAt_id' y))).add ((hasDerivAt_const y ((3 / 5) : ℝ)).mul (hasDerivAt_pow 2 y))).sub (((hasDerivAt_const y (2 : ℝ)).mul (hasDerivAt_id' y)).mul (Real.hasDerivAt_log yp.ne'))).neg, ?_⟩
    apply le_of_le_of_eq (sub_nonneg.mpr (piece0Base y (ha.trans yl) yr))
    norm_num
    first | ring1 | (field_simp; ring))
  replace hg := reverseSigns hg
  have ht := (div_pos he (pow_pos hp 1)).trans_le hg
  rw [lt_div_iff₀ (pow_pos hx 1), zero_mul] at ht
  exact sub_pos.mp ht

private theorem piece1 (x : ℝ) (ha : (21 / 10) ≤ x) (hb : x ≤ (14 / 5)) :
    (2 * x) * log x < ((-6 / 5) + (207 / 250) * x + (3 / 5) * x ^ 2) := by
  have hx : 0 < x := lt_of_lt_of_le (by norm_num : (0:ℝ) < (21 / 10)) ha
  have up := tangentUpper hx (by norm_num : (0:ℝ) < (49 / 20)) anchor1
  have pu := mul_le_mul_of_nonneg_left up (show 0 ≤ (2 * x) by positivity)
  have minor : 0 < x * ((-6 / 5) + (207 / 250) * x + (3 / 5) * x ^ 2) - (2 * x) * (x * ((8961 / 10000) - 1 + x / (49 / 20))) := by
    rw [show x * ((-6 / 5) + (207 / 250) * x + (3 / 5) * x ^ 2) - (2 * x) * (x * ((8961 / 10000) - 1 + x / (49 / 20))) =
      (371 / 31250) +
      (2329 / 24500) * ((14 / 5) - x) ^ 3 +
      (4281 / 4900) * (x - (21 / 10)) ^ 1 * ((14 / 5) - x) ^ 2 +
      (6094 / 6125) * (x - (21 / 10)) ^ 2 * ((14 / 5) - x) ^ 1 by ring]
    have hxa : 0 ≤ x - (21 / 10) := sub_nonneg.mpr ha
    have hbx : 0 ≤ (14 / 5) - x := sub_nonneg.mpr hb
    positivity
  apply lt_of_mul_lt_mul_left _ hx.le
  linarith only [minor, pu]

private theorem piece2Base (x : ℝ) (ha : (14 / 5) ≤ x) :
    (0 : ℝ) * log x ≤ ((6 / 5) + (-2) * x + (3 / 5) * x ^ 2) := by
  have hx : 0 < x := lt_of_lt_of_le (by norm_num : (0:ℝ) < (14 / 5)) ha
  have minor : 0 ≤ x * ((6 / 5) + (-2) * x + (3 / 5) * x ^ 2) := by
    rw [show x * ((6 / 5) + (-2) * x + (3 / 5) * x ^ 2) =
      (532 / 625) +
      (514 / 125) * (x - (14 / 5)) ^ 1 +
      (76 / 25) * (x - (14 / 5)) ^ 2 +
      (3 / 5) * (x - (14 / 5)) ^ 3 by ring]
    have hxa : 0 ≤ x - (14 / 5) := sub_nonneg.mpr ha
    positivity
  apply le_of_mul_le_mul_left _ hx
  linarith only [minor]

private theorem piece2 (x : ℝ) (ha : (14 / 5) ≤ x) :
    (2 * x) * log x < ((-6 / 5) + (207 / 250) * x + (3 / 5) * x ^ 2) := by
  have hx : 0 < x := lt_of_lt_of_le (by norm_num : (0:ℝ) < (14 / 5)) ha
  have hp : (0:ℝ) < (14 / 5) := by norm_num
  have he : 0 < ((-6 / 5) + (207 / 250) * (14 / 5) + (3 / 5) * (14 / 5) ^ 2) - (2 * (14 / 5)) * log (14 / 5) := by
    linarith only [anchor2]
  have hg := scaledGrowth (fun y ↦ (((-6 / 5) + (207 / 250) * y + (3 / 5) * y ^ 2) - (2 * y) * log y)) 1 hp ha (by
    intro y yl yr yp
    refine ⟨_, ((((hasDerivAt_const y ((-6 / 5) : ℝ)).add ((hasDerivAt_const y ((207 / 250) : ℝ)).mul (hasDerivAt_id' y))).add ((hasDerivAt_const y ((3 / 5) : ℝ)).mul (hasDerivAt_pow 2 y))).sub (((hasDerivAt_const y (2 : ℝ)).mul (hasDerivAt_id' y)).mul (Real.hasDerivAt_log yp.ne'))), ?_⟩
    apply le_of_le_of_eq (sub_nonneg.mpr (piece2Base y yl))
    norm_num
    first | ring1 | (field_simp; ring))
  have ht := (div_pos he (pow_pos hp 1)).trans_le hg
  rw [lt_div_iff₀ (pow_pos hx 1), zero_mul] at ht
  exact sub_pos.mp ht

theorem logBound (x : ℝ) (ha : (7 / 5) ≤ x) :
    (2 * x) * log x < ((-6 / 5) + (207 / 250) * x + (3 / 5) * x ^ 2) := by
  by_cases h0 : x ≤ (21 / 10)
  · exact piece0 x ha h0
  by_cases h1 : x ≤ (14 / 5)
  · exact piece1 x (le_of_not_ge h0) h1
  exact piece2 x (le_of_not_ge h1)

#print axioms logBound
end LogPolynomial
end
