import Cazenave.LargeRows

/-! After summing, a positive fraction of each local reserve remains. -/
namespace RadiusGap
open SimpleGraph Finset Real DiameterGap RandicGap
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {P : Finset V} {l : V → ℤ}
  {a b v i : V} {D : ℕ}

def reciprocalSum (P : Finset V) (l : V → ℤ) (D : ℕ) :=
  ∑ v ∈ rest P, 1/localRoot P l D v

theorem sum_floor (P : Finset V) (l : V → ℤ) (hD : 3 ≤ D) :
    ((rest P).card:ℝ) / √D ≤ reciprocalSum P l D := by
  have he : ((rest P).card:ℝ) / √D = ∑ _ ∈ rest P, 1/√(D:ℝ) := by
    rw [sum_const,nsmul_eq_mul,mul_one_div]
  rw [he]
  exact sum_le_sum fun v _ ↦ one_div_le_one_div_of_le (localRoot_pos P l hD v) (min_le_left ..)

theorem boundary (P : Finset V) (l : V → ℤ) (hD : 3 ≤ D)
    (hb : (D:ℝ)-1 ≤ (rest P).card) :
    √((rest P).card:ℝ) ≤ 3/2*reciprocalSum P l D := by
  have h : (3:ℝ) ≤ D := by exact_mod_cast hD
  have hroot : √(D:ℝ) ≤ 3/2*√((rest P).card:ℝ) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    linarith
  apply le_trans _ (mul_le_mul_of_nonneg_left (sum_floor P l hD) (show 0 ≤ (3:ℝ)/2 by norm_num))
  rw [← mul_div_assoc,le_div_iff₀ (Real.sqrt_pos.mpr (by linarith))]
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left hroot (Real.sqrt_nonneg _)
    _ = _ := by rw [mul_left_comm,Real.mul_self_sqrt (by positivity)]

namespace Frame
variable (f : Frame G P l a b)
include f

theorem large_columns (hD : 3 ≤ D) (hb : (D:ℝ)-1 ≤ (rest P).card) :
    (∑ v ∈ rest P, ∑ i ∈ nbr G P v, largeBill G P l a b i) ≤
      31/100 * reciprocalSum P l D := by
  have hs := f.two_per_level (Large.window (rest P) l) (Large.window_nonneg _ _) (P.image l) (by rfl)
  have he := Large.sum_windows (rest P) l (P.image l)
  have hu : Large.windows (rest P) l ≤ 14 * reciprocalSum P l D :=
    Large.overlap _ _ _ (localRoot_pos P l hD) (fun _ ↦ min_le_right ..)
  have hp : (∑ i ∈ P, Large.window (rest P) l (l i)) ≤ 28 * reciprocalSum P l D := by
    linarith only [he,hs,hu]
  apply le_trans (f.columns (1/100) (1/50) _ _ _ (by norm_num) (by norm_num)
    (Large.window_nonneg (rest P) l) (Large.window_upper _ _) hp)
  linarith only [boundary P l hD hb]

theorem large_sum (hd : Degrees G D) (hD : 3 ≤ D) (hb : (D:ℝ)-1 ≤ (rest P).card) :
    61/100 * ((D:ℝ)-1) ≤ √D * increase G P := by
  have h := sum_le_sum fun v hv ↦ f.large_row hd hD (v:=v) hv
  rw [sum_sub_distrib] at h
  have he : (∑ v ∈ rest P, (23/25)/localRoot P l D v) = 23/25 * reciprocalSum P l D := by
    unfold reciprocalSum
    rw [mul_sum]
    refine sum_congr rfl fun v _ ↦ ?_
    ring
  rw [he] at h
  have hs : 61/100 * reciprocalSum P l D ≤ increase G P := by
    linarith only [h,f.balance,f.large_columns hD hb]
  have ht : 0 < √(D:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < D by omega))
  rw [mul_comm (√(D:ℝ)),← div_le_iff₀ ht,mul_div_assoc]
  exact le_trans (mul_le_mul_of_nonneg_left
    ((div_le_div_of_nonneg_right hb ht.le).trans (sum_floor P l hD)) (by norm_num)) hs

#print axioms large_sum
end Frame
end
end RadiusGap
