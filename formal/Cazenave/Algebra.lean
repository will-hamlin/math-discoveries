import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Scalar inequalities for the Randić gap

Only real arithmetic appears here. Graph hypotheses enter in the later files.
-/

namespace RandicGap
open Real

noncomputable section

def b : ℝ := 1 - 1 / √2
def F (x : ℝ) := √x - √(x - 1)
def J (x : ℝ) := 1 / √(x - 1) - 1 / √x
def h (s : ℝ) := √s + 1 / 2 - (2 - √2) / √s

theorem rootTwo : (7 : ℝ) / 5 < √2 ∧ √2 < 2 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]
    norm_num
  · rw [Real.sqrt_lt (by norm_num) (by norm_num)]
    norm_num

theorem b_spec : 0 < b ∧ b < 1 / 2 ∧ 2 * b = 2 - √2 := by
  have hp : 0 < √(2:ℝ) := by positivity
  have hi : (1 : ℝ) / √2 = √2 / 2 := by
    rw [div_eq_div_iff hp.ne' (by norm_num)]
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  unfold b
  rw [hi]
  exact ⟨by linarith [rootTwo.2], by linarith [rootTwo.1], by ring⟩

theorem F_eq {x : ℝ} (hx : 1 < x) : F x = 1 / (√x + √(x-1)) := by
  have h0 : 0 < x := by linarith
  have h1 : 0 < x - 1 := by linarith
  unfold F
  rw [eq_div_iff (by positivity)]
  nlinarith [Real.sq_sqrt h0.le, Real.sq_sqrt h1.le]

theorem F_pos {x : ℝ} (hx : 1 < x) : 0 < F x := by
  have h0 : 0 < x := by linarith
  rw [F_eq hx]
  positivity

theorem F_anti {x y : ℝ} (hx : 1 < x) (hxy : x ≤ y) : F y ≤ F x := by
  have h0 : 0 < x := by linarith
  rw [F_eq (hx.trans_le hxy), F_eq hx]
  exact one_div_le_one_div_of_le (by positivity)
    (add_le_add (Real.sqrt_le_sqrt hxy) (Real.sqrt_le_sqrt (by linarith)))

theorem J_eq {x : ℝ} (hx : 1 < x) : J x = F x / (√(x-1) * √x) := by
  have h0 : 0 < x := by linarith
  have h1 : 0 < x - 1 := by linarith
  unfold F J
  field_simp

theorem J_pos {x : ℝ} (hx : 1 < x) : 0 < J x := by
  have h0 : 0 < x := by linarith
  have h1 : 0 < x - 1 := by linarith
  rw [J_eq hx]
  exact div_pos (F_pos hx) (by positivity)

theorem J_anti {x y : ℝ} (hx : 1 < x) (hxy : x ≤ y) : J y ≤ J x := by
  have h0 : 0 < x := by linarith
  have h1 : 0 < x - 1 := by linarith
  rw [J_eq (hx.trans_le hxy), J_eq hx]
  exact div_le_div₀ (F_pos hx).le (F_anti hx hxy) (by positivity) (by gcongr)

theorem correction {x : ℝ} (hx : 1 < x) :
    F x - 1 / (2 * √x) = F x ^ 2 / (2 * √x) := by
  have h0 : 0 < x := by linarith
  have h1 : 0 < x - 1 := by linarith
  unfold F
  field_simp
  nlinarith [Real.sq_sqrt h0.le, Real.sq_sqrt h1.le]

theorem increment_drop {d s : ℝ} (hd : 1 < d) (hds : d ≤ s - 1) :
    F s + J s / 2 ≤ F d := by
  have hd0 : 0 < d := by linarith
  have hs : 1 < s := by linarith
  have hds' : d ≤ s := by linarith
  have hcorr : F s - 1 / (2 * √s) ≤ F d - 1 / (2 * √d) := by
    rw [correction hd, correction hs]
    exact div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (F_pos hs).le (F_anti hd hds') 2)
      (by positivity) (by gcongr)
  have hrec := one_div_le_one_div_of_le (Real.sqrt_pos.2 hd0) (Real.sqrt_le_sqrt hds)
  unfold J
  rw [show (1:ℝ) / (2 * √s) = (1 / √s) / 2 by ring,
      show (1:ℝ) / (2 * √d) = (1 / √d) / 2 by ring] at hcorr
  linarith

theorem h_diff (s : ℝ) : h s - h (s - 1) = F s + J s * (2 * b) := by
  rw [b_spec.2.2]
  unfold h F J
  ring

/-- The old-neighbor deficit is at least b, or at least 2b for a universal vertex. -/
theorem add_leaf {d s deficit : ℝ} (hd : 1 < d)
    (split : (d = s ∧ 2 * b ≤ deficit) ∨ (d ≤ s - 1 ∧ b ≤ deficit)) :
    h s - h (s - 1) ≤ F d + J d * deficit := by
  rw [h_diff]
  rcases split with ⟨rfl, hdef⟩ | ⟨hds, hdef⟩
  · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hdef (J_pos hd).le)
  · have h1 := increment_drop hd hds
    have h2 := mul_le_mul (J_anti hd (show d ≤ s by linarith)) hdef
      b_spec.1.le (J_pos hd).le
    have h3 := mul_le_mul_of_nonneg_left b_spec.2.1.le
      (J_pos (show 1 < s by linarith)).le
    linarith


/-- The factorization at the minimum-degree-two starting graphs. -/
theorem core_lower {s : ℝ} (hs : 2 ≤ s) :
    h s ≤ √(2*s) - 1/2 := by
  have hs0 : 0 < s := by linarith
  have hx : 0 < √s := by positivity
  have htt : √2 ≤ √s := Real.sqrt_le_sqrt hs
  have hp := mul_nonneg
    (mul_nonneg (sub_nonneg.mpr (show 1 ≤ √2 by linarith [rootTwo.1]))
      (sub_nonneg.mpr (show 1 ≤ √s by linarith [rootTwo.1])))
    (sub_nonneg.mpr htt)
  have h2 := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have he := congrArg (fun x : ℝ => x * √s) h2
  unfold h
  rw [Real.sqrt_mul (by norm_num)]
  field_simp
  nlinarith only [hp, h2, he]

theorem core_step {s ρ m R : ℝ} (hs : 2 ≤ s) (hρ : 0 < ρ)
    (hedge : m ≤ ρ * R) (hdegree : ρ ^ 2 ≤ 2 * m - 2 * s + ρ) :
    h s ≤ R := by
  apply (core_lower hs).trans
  apply le_of_mul_le_mul_left _ hρ
  nlinarith [sq_nonneg (ρ - √(2*s)), Real.sq_sqrt (show 0 ≤ 2*s by linarith)]

theorem path_four : h 3 < √2 + 1 / 2 := by
  have h2 : 0 < √(2:ℝ) := by positivity
  have h3 : 0 < √(3:ℝ) := by positivity
  have hsq2 := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hsq3 := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have h6 : (1:ℝ) + √2 < √2 * √3 := by
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rw [mul_pow, hsq2, hsq3]
    have : √(2:ℝ) < 3 / 2 := by
      rw [Real.sqrt_lt (by norm_num) (by norm_num)]
      norm_num
    nlinarith
  unfold h
  field_simp
  nlinarith

theorem away_from_star {s : ℝ} (hs : 5 ≤ s) : √(s + 1) < h s := by
  have h0 : 0 < s := by linarith
  have h1 : 1 < s + 1 := by linarith
  have hhigh : 11 / 5 < √s := by
    rw [Real.lt_sqrt (by norm_num)]
    linarith
  have hd : F (s + 1) ≤ 1 / (2 * √s) := by
    rw [F_eq h1, add_sub_cancel_right]
    apply one_div_le_one_div_of_le (by positivity)
    linarith [Real.sqrt_le_sqrt (show s ≤ s + 1 by linarith)]
  have margin : 1 / (2 * √s) + (2 - √2) / √s < (1:ℝ) / 2 := by
    field_simp
    linarith [rootTwo.1]
  unfold F at hd
  rw [add_sub_cancel_right] at hd
  unfold h
  linarith

/-- The trace keeps a square even after discarding (R-ρ)^2. -/
theorem keep_square {ρ t m R s : ℝ}
    (hedge : m ≤ ρ * R)
    (htrace : ρ^2 + (max t 0)^2 + s ≤ 2*m) :
    s + (max t 0)^2 + (R-ρ)^2 ≤ R^2 := by
  nlinarith

/-- For a nonstar of order at least six, the desired conclusion is strict. -/
theorem strict_large {ρ t m R s : ℝ} (hs : 5 ≤ s)
    (hedge : m ≤ ρ * R)
    (htrace : ρ^2 + (max t 0)^2 + s ≤ 2*m)
    (hgap : h s ≤ R) : s + t < R^2 := by
  by_cases ht : 1 < t
  · have hsq := keep_square hedge htrace
    rw [max_eq_left (show 0 ≤ t by linarith)] at hsq
    nlinarith [sq_nonneg (R-ρ)]
  · have hg := lt_of_lt_of_le (away_from_star hs) hgap
    have : s + 1 < R^2 := by
      rw [← Real.sqrt_lt (by linarith) (le_trans (Real.sqrt_nonneg _) hg.le)]
      exact hg
    linarith

end
end RandicGap
