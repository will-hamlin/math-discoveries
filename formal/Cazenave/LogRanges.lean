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

namespace Case0
private theorem anchor0 : log (29 / 20) ≤ (19 / 50) := by
  apply taylorUpper (by norm_num) (by norm_num) 3 1 (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial]

private theorem piece0 (x : ℝ) (ha : (7 / 5) ≤ x) (hb : x ≤ (3 / 2)) :
    (4 * x) * log x < ((-89 / 100) + (207 / 250) * x + x ^ 2) := by
  have hx : 0 < x := lt_of_lt_of_le (by norm_num : (0:ℝ) < (7 / 5)) ha
  have up := tangentUpper hx (by norm_num : (0:ℝ) < (29 / 20)) anchor0
  have pu := mul_le_mul_of_nonneg_left up (show 0 ≤ (4 * x) by positivity)
  have minor : 0 < x * ((-89 / 100) + (207 / 250) * x + x ^ 2) - (4 * x) * (x * ((19 / 50) - 1 + x / (29 / 20))) := by
    rw [show x * ((-89 / 100) + (207 / 250) * x + x ^ 2) - (4 * x) * (x * ((19 / 50) - 1 + x / (29 / 20))) =
      (5007 / 29000) +
      (173543 / 725) * ((3 / 2) - x) ^ 3 +
      (13032 / 25) * (x - (7 / 5)) ^ 1 * ((3 / 2) - x) ^ 2 +
      (41132 / 145) * (x - (7 / 5)) ^ 2 * ((3 / 2) - x) ^ 1 by ring]
    have hxa : 0 ≤ x - (7 / 5) := sub_nonneg.mpr ha
    have hbx : 0 ≤ (3 / 2) - x := sub_nonneg.mpr hb
    positivity
  apply lt_of_mul_lt_mul_left _ hx.le
  linarith only [minor, pu]

theorem logBound0 (x : ℝ) (ha : (7 / 5) ≤ x) (hb : x ≤ (3 / 2)) :
    (4 * x) * log x < ((-89 / 100) + (207 / 250) * x + x ^ 2) := by
  exact piece0 x ha hb

#print axioms logBound0
end Case0

namespace Case1
private theorem anchor0 : log (7 / 4) ≤ (14 / 25) := by
  apply taylorUpper (by norm_num) (by norm_num) 5 1 (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial]

private theorem piece0 (x : ℝ) (ha : (17 / 10) ≤ x) (hb : x ≤ (9 / 5)) :
    (4 * x) * log x < ((-109 / 100) + (207 / 250) * x + (6 / 5) * x ^ 2) := by
  have hx : 0 < x := lt_of_lt_of_le (by norm_num : (0:ℝ) < (17 / 10)) ha
  have up := tangentUpper hx (by norm_num : (0:ℝ) < (7 / 4)) anchor0
  have pu := mul_le_mul_of_nonneg_left up (show 0 ≤ (4 * x) by positivity)
  have minor : 0 < x * ((-109 / 100) + (207 / 250) * x + (6 / 5) * x ^ 2) - (4 * x) * (x * ((14 / 25) - 1 + x / (7 / 4))) := by
    rw [show x * ((-109 / 100) + (207 / 250) * x + (6 / 5) * x ^ 2) - (4 * x) * (x * ((14 / 25) - 1 + x / (7 / 4))) =
      (7983 / 87500) +
      (7034 / 35) * ((9 / 5) - x) ^ 3 +
      (10813 / 25) * (x - (17 / 10)) ^ 1 * ((9 / 5) - x) ^ 2 +
      (40711 / 175) * (x - (17 / 10)) ^ 2 * ((9 / 5) - x) ^ 1 by ring]
    have hxa : 0 ≤ x - (17 / 10) := sub_nonneg.mpr ha
    have hbx : 0 ≤ (9 / 5) - x := sub_nonneg.mpr hb
    positivity
  apply lt_of_mul_lt_mul_left _ hx.le
  linarith only [minor, pu]

theorem logBound1 (x : ℝ) (ha : (17 / 10) ≤ x) (hb : x ≤ (9 / 5)) :
    (4 * x) * log x < ((-109 / 100) + (207 / 250) * x + (6 / 5) * x ^ 2) := by
  exact piece0 x ha hb

#print axioms logBound1
end Case1

namespace Case2
private theorem anchor0 : log 2 ≤ (7 / 10) := by
  apply taylorUpper (by norm_num) (by norm_num) 4 1 (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial]

private theorem piece0 (x : ℝ) (ha : (199 / 100) ≤ x) (hb : x ≤ (201 / 100)) :
    (4 * x) * log x < ((-59 / 50) + (207 / 250) * x + (129 / 100) * x ^ 2) := by
  have hx : 0 < x := lt_of_lt_of_le (by norm_num : (0:ℝ) < (199 / 100)) ha
  have up := tangentUpper hx (by norm_num : (0:ℝ) < 2) anchor0
  have pu := mul_le_mul_of_nonneg_left up (show 0 ≤ (4 * x) by positivity)
  have minor : 0 < x * ((-59 / 50) + (207 / 250) * x + (129 / 100) * x ^ 2) - (4 * x) * (x * ((7 / 10) - 1 + x / 2)) := by
    rw [show x * ((-59 / 50) + (207 / 250) * x + (129 / 100) * x ^ 2) - (4 * x) * (x * ((7 / 10) - 1 + x / 2)) =
      (5589609 / 100000000) +
      (1588071 / 400) * ((201 / 100) - x) ^ 3 +
      (40258 / 5) * (x - (199 / 100)) ^ 1 * ((201 / 100) - x) ^ 2 +
      (1632853 / 400) * (x - (199 / 100)) ^ 2 * ((201 / 100) - x) ^ 1 by ring]
    have hxa : 0 ≤ x - (199 / 100) := sub_nonneg.mpr ha
    have hbx : 0 ≤ (201 / 100) - x := sub_nonneg.mpr hb
    positivity
  apply lt_of_mul_lt_mul_left _ hx.le
  linarith only [minor, pu]

theorem logBound2 (x : ℝ) (ha : (199 / 100) ≤ x) (hb : x ≤ (201 / 100)) :
    (4 * x) * log x < ((-59 / 50) + (207 / 250) * x + (129 / 100) * x ^ 2) := by
  exact piece0 x ha hb

#print axioms logBound2
end Case2

namespace Case3
private theorem anchor0 : log (447 / 200) ≤ (161 / 200) := by
  apply taylorUpper (by norm_num) (by norm_num) 6 1 (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial]

private theorem piece0 (x : ℝ) (ha : (223 / 100) ≤ x) (hb : x ≤ (56 / 25)) :
    (4 * x) * log x < ((-121 / 100) + (207 / 250) * x + (33 / 25) * x ^ 2) := by
  have hx : 0 < x := lt_of_lt_of_le (by norm_num : (0:ℝ) < (223 / 100)) ha
  have up := tangentUpper hx (by norm_num : (0:ℝ) < (447 / 200)) anchor0
  have pu := mul_le_mul_of_nonneg_left up (show 0 ≤ (4 * x) by positivity)
  have minor : 0 < x * ((-121 / 100) + (207 / 250) * x + (33 / 25) * x ^ 2) - (4 * x) * (x * ((161 / 200) - 1 + x / (447 / 200))) := by
    rw [show x * ((-121 / 100) + (207 / 250) * x + (33 / 25) * x ^ 2) - (4 * x) * (x * ((161 / 200) - 1 + x / (447 / 200))) =
      (13731326 / 174609375) +
      (118584713 / 11175) * ((56 / 25) - x) ^ 3 +
      (534428 / 25) * (x - (223 / 100)) ^ 1 * ((56 / 25) - x) ^ 2 +
      (40103284 / 3725) * (x - (223 / 100)) ^ 2 * ((56 / 25) - x) ^ 1 by ring]
    have hxa : 0 ≤ x - (223 / 100) := sub_nonneg.mpr ha
    have hbx : 0 ≤ (56 / 25) - x := sub_nonneg.mpr hb
    positivity
  apply lt_of_mul_lt_mul_left _ hx.le
  linarith only [minor, pu]

theorem logBound3 (x : ℝ) (ha : (223 / 100) ≤ x) (hb : x ≤ (56 / 25)) :
    (4 * x) * log x < ((-121 / 100) + (207 / 250) * x + (33 / 25) * x ^ 2) := by
  exact piece0 x ha hb

#print axioms logBound3
end Case3

namespace Case4
private theorem anchor0 : log (489 / 200) ≤ (9 / 10) := by
  apply taylorUpper (by norm_num) (by norm_num) 5 1 (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial]

private theorem piece0 (x : ℝ) (ha : (61 / 25) ≤ x) (hb : x ≤ (49 / 20)) :
    (4 * x) * log x < ((-123 / 100) + (207 / 250) * x + (67 / 50) * x ^ 2) := by
  have hx : 0 < x := lt_of_lt_of_le (by norm_num : (0:ℝ) < (61 / 25)) ha
  have up := tangentUpper hx (by norm_num : (0:ℝ) < (489 / 200)) anchor0
  have pu := mul_le_mul_of_nonneg_left up (show 0 ≤ (4 * x) by positivity)
  have minor : 0 < x * ((-123 / 100) + (207 / 250) * x + (67 / 50) * x ^ 2) - (4 * x) * (x * ((9 / 10) - 1 + x / (489 / 200))) := by
    rw [show x * ((-123 / 100) + (207 / 250) * x + (67 / 50) * x ^ 2) - (4 * x) * (x * ((9 / 10) - 1 + x / (489 / 200))) =
      (914879 / 195600000) +
      (130422877 / 24450) * ((49 / 20) - x) ^ 3 +
      (107627 / 10) * (x - (61 / 25)) ^ 1 * ((49 / 20) - x) ^ 2 +
      (1769765 / 326) * (x - (61 / 25)) ^ 2 * ((49 / 20) - x) ^ 1 by ring]
    have hxa : 0 ≤ x - (61 / 25) := sub_nonneg.mpr ha
    have hbx : 0 ≤ (49 / 20) - x := sub_nonneg.mpr hb
    positivity
  apply lt_of_mul_lt_mul_left _ hx.le
  linarith only [minor, pu]

theorem logBound4 (x : ℝ) (ha : (61 / 25) ≤ x) (hb : x ≤ (49 / 20)) :
    (4 * x) * log x < ((-123 / 100) + (207 / 250) * x + (67 / 50) * x ^ 2) := by
  exact piece0 x ha hb

#print axioms logBound4
end Case4

namespace Case5
private theorem anchor0 : log (66 / 25) ≤ (971 / 1000) := by
  apply taylorUpper (by norm_num) (by norm_num) 7 1 (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial]

private theorem piece0Base (x : ℝ) (ha : (66 / 25) ≤ x) (hb : x ≤ 8) :
    (0 : ℝ) * log x ≤ ((339 / 250) + (-4) * x + (339 / 250) * x ^ 2) := by
  have hx : 0 < x := lt_of_lt_of_le (by norm_num : (0:ℝ) < (66 / 25)) ha
  have minor : 0 ≤ x * ((339 / 250) + (-4) * x + (339 / 250) * x ^ 2) := by
    rw [show x * ((339 / 250) + (-4) * x + (339 / 250) * x ^ 2) =
      (1272447 / 300763000) * (8 - x) ^ 3 +
      (1874529 / 6015260) * (x - (66 / 25)) ^ 1 * (8 - x) ^ 2 +
      (4494455 / 2406104) * (x - (66 / 25)) ^ 2 * (8 - x) ^ 1 +
      (1754375 / 601526) * (x - (66 / 25)) ^ 3 by ring]
    have hxa : 0 ≤ x - (66 / 25) := sub_nonneg.mpr ha
    have hbx : 0 ≤ 8 - x := sub_nonneg.mpr hb
    positivity
  apply le_of_mul_le_mul_left _ hx
  linarith only [minor]

private theorem piece0 (x : ℝ) (ha : (66 / 25) ≤ x) (hb : x ≤ 8) :
    (4 * x) * log x < ((-339 / 250) + (207 / 250) * x + (339 / 250) * x ^ 2) := by
  have hx : 0 < x := lt_of_lt_of_le (by norm_num : (0:ℝ) < (66 / 25)) ha
  have hp : (0:ℝ) < (66 / 25) := by norm_num
  have he : 0 < ((-339 / 250) + (207 / 250) * (66 / 25) + (339 / 250) * (66 / 25) ^ 2) - (4 * (66 / 25)) * log (66 / 25) := by
    linarith only [anchor0]
  have hg := scaledGrowth (fun y ↦ (((-339 / 250) + (207 / 250) * y + (339 / 250) * y ^ 2) - (4 * y) * log y)) 1 hp ha (by
    intro y yl yr yp
    refine ⟨_, ((((hasDerivAt_const y ((-339 / 250) : ℝ)).add ((hasDerivAt_const y ((207 / 250) : ℝ)).mul (hasDerivAt_id' y))).add ((hasDerivAt_const y ((339 / 250) : ℝ)).mul (hasDerivAt_pow 2 y))).sub (((hasDerivAt_const y (4 : ℝ)).mul (hasDerivAt_id' y)).mul (Real.hasDerivAt_log yp.ne'))), ?_⟩
    apply le_of_le_of_eq (sub_nonneg.mpr (piece0Base y yl (yr.trans hb)))
    norm_num
    first | ring1 | (field_simp; ring))
  have ht := (div_pos he (pow_pos hp 1)).trans_le hg
  rw [lt_div_iff₀ (pow_pos hx 1), zero_mul] at ht
  exact sub_pos.mp ht

theorem logBound5 (x : ℝ) (ha : (66 / 25) ≤ x) (hb : x ≤ 8) :
    (4 * x) * log x < ((-339 / 250) + (207 / 250) * x + (339 / 250) * x ^ 2) := by
  exact piece0 x ha hb

#print axioms logBound5
end Case5

namespace Case6
private theorem anchor0 : log (109 / 10) ≤ (12 / 5) := by
  apply taylorUpper (by norm_num) (by norm_num) 5 3 (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial]

private theorem piece0 (x : ℝ) (ha : (39 / 5) ≤ x) (hb : x ≤ 14) :
    (4 * x) * log x < ((-26 / 25) + (207 / 250) * x + (26 / 25) * x ^ 2) := by
  have hx : 0 < x := lt_of_lt_of_le (by norm_num : (0:ℝ) < (39 / 5)) ha
  have up := tangentUpper hx (by norm_num : (0:ℝ) < (109 / 10)) anchor0
  have pu := mul_le_mul_of_nonneg_left up (show 0 ≤ (4 * x) by positivity)
  have minor : 0 < x * ((-26 / 25) + (207 / 250) * x + (26 / 25) * x ^ 2) - (4 * x) * (x * ((12 / 5) - 1 + x / (109 / 10))) := by
    rw [show x * ((-26 / 25) + (207 / 250) * x + (26 / 25) * x ^ 2) - (4 * x) * (x * ((12 / 5) - 1 + x / (109 / 10))) =
      (2853903 / 136250) +
      (3226249 / 2618725) * (x - (39 / 5)) ^ 1 * (14 - x) ^ 2 +
      (40693 / 9610) * (x - (39 / 5)) ^ 2 * (14 - x) ^ 1 +
      (3850027 / 1047490) * (x - (39 / 5)) ^ 3 by ring]
    have hxa : 0 ≤ x - (39 / 5) := sub_nonneg.mpr ha
    have hbx : 0 ≤ 14 - x := sub_nonneg.mpr hb
    positivity
  apply lt_of_mul_lt_mul_left _ hx.le
  linarith only [minor, pu]

theorem logBound6 (x : ℝ) (ha : (39 / 5) ≤ x) (hb : x ≤ 14) :
    (4 * x) * log x < ((-26 / 25) + (207 / 250) * x + (26 / 25) * x ^ 2) := by
  exact piece0 x ha hb

#print axioms logBound6
end Case6

namespace Case7
private theorem anchor0 : log (159 / 10) ≤ (14 / 5) := by
  apply taylorUpper (by norm_num) (by norm_num) 5 3 (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial]

private theorem piece0 (x : ℝ) (ha : (69 / 5) ≤ x) (hb : x ≤ 18) :
    (4 * x) * log x < ((-18 / 25) + (207 / 250) * x + (18 / 25) * x ^ 2) := by
  have hx : 0 < x := lt_of_lt_of_le (by norm_num : (0:ℝ) < (69 / 5)) ha
  have up := tangentUpper hx (by norm_num : (0:ℝ) < (159 / 10)) anchor0
  have pu := mul_le_mul_of_nonneg_left up (show 0 ≤ (4 * x) by positivity)
  have minor : 0 < x * ((-18 / 25) + (207 / 250) * x + (18 / 25) * x ^ 2) - (4 * x) * (x * ((14 / 5) - 1 + x / (159 / 10))) := by
    rw [show x * ((-18 / 25) + (207 / 250) * x + (18 / 25) * x ^ 2) - (4 * x) * (x * ((14 / 5) - 1 + x / (159 / 10))) =
      (2531403 / 331250) +
      (335059 / 64925) * (x - (69 / 5)) ^ 1 * (18 - x) ^ 2 +
      (32883 / 2450) * (x - (69 / 5)) ^ 2 * (18 - x) ^ 1 +
      (3400519 / 389550) * (x - (69 / 5)) ^ 3 by ring]
    have hxa : 0 ≤ x - (69 / 5) := sub_nonneg.mpr ha
    have hbx : 0 ≤ 18 - x := sub_nonneg.mpr hb
    positivity
  apply lt_of_mul_lt_mul_left _ hx.le
  linarith only [minor, pu]

theorem logBound7 (x : ℝ) (ha : (69 / 5) ≤ x) (hb : x ≤ 18) :
    (4 * x) * log x < ((-18 / 25) + (207 / 250) * x + (18 / 25) * x ^ 2) := by
  exact piece0 x ha hb

#print axioms logBound7
end Case7

namespace Case8
private theorem anchor0 : log 18 ≤ (29 / 10) := by
  apply taylorUpper (by norm_num) (by norm_num) 5 3 (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial]

private theorem piece0 (x : ℝ) (ha : 18 ≤ x) :
    (4 * x) * log x < ((-61 / 100) + (207 / 250) * x + (61 / 100) * x ^ 2) := by
  have hx : 0 < x := lt_of_lt_of_le (by norm_num : (0:ℝ) < 18) ha
  have up := tangentUpper hx (by norm_num : (0:ℝ) < 18) anchor0
  have pu := mul_le_mul_of_nonneg_left up (show 0 ≤ (4 * x) by positivity)
  have minor : 0 < x * ((-61 / 100) + (207 / 250) * x + (61 / 100) * x ^ 2) - (4 * x) * (x * ((29 / 10) - 1 + x / 18)) := by
    rw [show x * ((-61 / 100) + (207 / 250) * x + (61 / 100) * x ^ 2) - (4 * x) * (x * ((29 / 10) - 1 + x / 18)) =
      (14103 / 250) +
      (66259 / 500) * (x - 18) ^ 1 +
      (1771 / 125) * (x - 18) ^ 2 +
      (349 / 900) * (x - 18) ^ 3 by ring]
    have hxa : 0 ≤ x - 18 := sub_nonneg.mpr ha
    positivity
  apply lt_of_mul_lt_mul_left _ hx.le
  linarith only [minor, pu]

theorem logBound8 (x : ℝ) (ha : 18 ≤ x) :
    (4 * x) * log x < ((-61 / 100) + (207 / 250) * x + (61 / 100) * x ^ 2) := by
  exact piece0 x ha

#print axioms logBound8
end Case8

end LogPolynomial
end
