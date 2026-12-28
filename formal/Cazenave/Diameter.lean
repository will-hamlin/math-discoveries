import Cazenave.LogDiameter

/-!
The final scalar step in the geodesic argument. The hypotheses on the
exterior weight and the layer overlap are the combinatorial obligations.
LogDiameter is generated from the independently stated input diameter-log.json.
-/
namespace DiameterGap
open Real

theorem log_step {d : ℝ} (hd : 2 ≤ d) :
    log d < 2 * √2 - 2 + 3 * (d - 2) / (5 * √d) := by
  have hd0 : 0 < d := by linarith
  have hs : 0 < √d := by positivity
  have hr : 7 / 5 ≤ √d := by
    apply le_of_lt
    rw [Real.lt_sqrt (by norm_num)]
    linarith
  have ht : (207:ℝ) / 250 < 2 * √2 - 2 := by
    have hu : (707:ℝ)/500 < √2 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    linarith
  have h := LogPolynomial.logBound √d hr
  rw [Real.log_sqrt hd0.le, Real.sq_sqrt hd0.le] at h
  have h' : √d * (3 * (d - 2) / (5 * √d)) = (3/5) * (d-2) := by
    field_simp
  apply lt_of_mul_lt_mul_left _ hs.le
  rw [mul_add, h']
  linarith only [h, mul_lt_mul_of_pos_left ht hs]

theorem layer_sum {T U : ℝ} (ht : 0 ≤ T) (hu : 0 ≤ U)
    (ho : U ^ 2 ≤ T * (4 + √3) * U) :
    3 / 5 * T ≤ T - 5 / 72 * U := by
  have h3 : √(3:ℝ) < 44 / 25 := by
    rw [Real.sqrt_lt (by norm_num) (by norm_num)]
    norm_num
  rcases hu.eq_or_lt with hzero | hpos
  · linarith
  have h : U ≤ T * (4 + √3) := by
    apply le_of_mul_le_mul_right _ hpos
    simpa only [sq] using ho
  linarith only [h, mul_le_mul_of_nonneg_left h3.le ht]

theorem diameter_of_layers {d R D b ρ T U : ℝ}
    (hd : 2 ≤ d) (hρ : 0 < ρ) (hmax : ρ ≤ d) (hb : d - 2 ≤ b)
    (ht : 0 ≤ T) (hu : 0 ≤ U)
    (ho : U ^ 2 ≤ T * (4 + √3) * U)
    (htb : b ≤ T * √d)
    (hcost : T - 5 / 72 * U ≤ 2 * R - (D + 2 * √2 - 2)) :
    D + log ρ < 2 * R := by
  have h0 : 0 < d := by linarith
  have h : 3 * (d - 2) / (5 * √d) ≤ 3 / 5 * T := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  linarith only [Real.log_le_log hρ hmax, log_step hd, h, layer_sum ht hu ho, hcost]

theorem small_diameter {R D d ρ : ℝ} (hsmall : D ≤ 2)
    (hρ : 0 < ρ) (hmax : ρ ≤ d) (hd : 1 < d) (hr : √d ≤ R) :
    D + log ρ < 2 * R := by
  have hp : 0 < d := by linarith
  have hs : 1 < √d := by
    rw [Real.lt_sqrt (by norm_num)]
    simpa
  have hlog := Real.log_lt_sub_one_of_pos (by positivity : 0 < √d) (ne_of_gt hs)
  rw [Real.log_sqrt hp.le] at hlog
  linarith [Real.log_le_log hρ hmax]

#print axioms diameter_of_layers
#print axioms small_diameter
end DiameterGap
