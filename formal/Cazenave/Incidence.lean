import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
An incidence of a vertex outside a geodesic with a vertex on it.
The variables s, t, r, m are square roots of the path degree, the updated
degree, the outside degree and its closed-neighborhood maximum. The path
weight w and the charge denominator B depend only on the position.
-/
namespace DiameterGap
open Real
noncomputable section
set_option maxHeartbeats 1200000

def g (z : ℝ) : ℝ := (2 * √(6*z-3) - 1) / 3

private def disc (a B z y : ℝ) : ℝ :=
  4 * (a*z-y) * (z^2-1) - B * (a*z-2*y)^2

private def Parameters (a B : ℝ) : Prop :=
  (a=10/7 ∧ B=120) ∨ (a=12/7 ∧ B=72)

private theorem ordinary_disc (h : ℝ) (hh : 4 ≤ h) :
    0 ≤ disc (10/7) 120 ((h^2+3)/6) ((2*h-1)/3) := by
  by_cases h6 : h ≤ 6
  · have h₁ := sub_nonneg.mpr hh
    have h₂ := sub_nonneg.mpr h6
    apply nonneg_of_mul_nonneg_right _ (show 0 < (84672 : ℝ) by norm_num)
    rw [show 84672 * disc (10/7) 120 ((h^2+3)/6) ((2*h-1)/3) =
      621450 * (h - 4) ^ 6 +
      3115368 * (h - 4) ^ 5 * (6 - h) ^ 1 +
      6337086 * (h - 4) ^ 4 * (6 - h) ^ 2 +
      6552720 * (h - 4) ^ 3 * (6 - h) ^ 3 +
      3584758 * (h - 4) ^ 2 * (6 - h) ^ 4 +
      974376 * (h - 4) ^ 1 * (6 - h) ^ 5 +
      101410 * (6 - h) ^ 6 by unfold disc; ring]
    positivity
  · have h₁ := sub_nonneg.mpr (le_of_not_ge h6)
    apply nonneg_of_mul_nonneg_right _ (show 0 < (1323 : ℝ) by norm_num)
    rw [show 1323 * disc (10/7) 120 ((h^2+3)/6) ((2*h-1)/3) =
      35 * (h - 6) ^ 6 +
      1162 * (h - 6) ^ 5 +
      7324 * (h - 6) ^ 4 +
      8868 * (h - 6) ^ 3 +
      20499 * (h - 6) ^ 2 +
      306666 * (h - 6) ^ 1 +
      621450 by unfold disc; ring]
    positivity

private theorem special_disc (h : ℝ) (hh : 3 ≤ h) :
    0 ≤ disc (12/7) 72 ((h^2+3)/6) ((2*h-1)/3) := by
  by_cases h6 : h ≤ 6
  · have h₁ := sub_nonneg.mpr hh
    have h₂ := sub_nonneg.mpr h6
    apply nonneg_of_mul_nonneg_right _ (show 0 < (964467 : ℝ) by norm_num)
    rw [show 964467 * disc (12/7) 72 ((h^2+3)/6) ((2*h-1)/3) =
      249615 * (h - 3) ^ 6 +
      1164888 * (h - 3) ^ 5 * (6 - h) ^ 1 +
      2627667 * (h - 3) ^ 4 * (6 - h) ^ 2 +
      2726244 * (h - 3) ^ 3 * (6 - h) ^ 3 +
      1321056 * (h - 3) ^ 2 * (6 - h) ^ 4 +
      303696 * (h - 3) ^ 1 * (6 - h) ^ 5 +
      27108 * (6 - h) ^ 6 by unfold disc; ring]
    positivity
  · have h₁ := sub_nonneg.mpr (le_of_not_ge h6)
    apply nonneg_of_mul_nonneg_right _ (show 0 < (1323 : ℝ) by norm_num)
    rw [show 1323 * disc (12/7) 72 ((h^2+3)/6) ((2*h-1)/3) =
      42 * (h - 6) ^ 6 +
      1414 * (h - 6) ^ 5 +
      12391 * (h - 6) ^ 4 +
      41772 * (h - 6) ^ 3 +
      60828 * (h - 6) ^ 2 +
      110934 * (h - 6) ^ 1 +
      249615 by unfold disc; ring]
    positivity

private theorem large_disc {a B z : ℝ} (hab : Parameters a B)
    (hz : 2 ≤ z) (hbig : 2*g z < a*z) :
    0 ≤ disc a B z (g z) := by
  let h := √(6*z-3)
  have h3 : 3 ≤ h := by
    unfold h
    rw [Real.le_sqrt (by norm_num) (by linarith)]
    linarith
  have he : z = (h^2+3)/6 := by
    unfold h
    linarith [Real.sq_sqrt (show 0 ≤ 6*z-3 by linarith)]
  have hg : g z = (2*h-1)/3 := rfl
  rw [hg, he] at hbig ⊢
  rcases hab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · apply ordinary_disc
    by_contra! h4
    nlinarith only [hbig, mul_nonneg (sub_nonneg.mpr h3) (sub_nonneg.mpr h4.le), h4, h3]
  · exact special_disc h h3

private theorem g_lower {z : ℝ} (hz : 1 ≤ z) : 2/3 ≤ g z := by
  have h : 3/2 ≤ √(6*z-3) := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]
    linarith
  unfold g
  linarith

private theorem small_g {z : ℝ} (hz : 1 ≤ z) (h2 : z ≤ 2) :
    4 / 5 * z ≤ g z := by
  have h : (12*z+5)/10 ≤ √(6*z-3) := by
    rw [Real.le_sqrt (by linarith) (by linarith)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr h2)]
  unfold g
  linarith

private theorem scaled_loss {a B z u : ℝ} (hab : Parameters a B)
    (hb : 0 < B) (hz : 2 ≤ z) (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    (1-u^2) * (a*z*u/(1+u) - g z) ≤ (z^2-1)/B := by
  have hg : 0 < g z := by linarith [g_lower (show 1 ≤ z by linarith)]
  have hu0 : 0 < 1 + u := by linarith
  by_cases h : a*z ≤ 2*g z
  · have hh : a*z*u/(1+u) ≤ g z := by
      rw [div_le_iff₀ hu0]
      linarith [mul_le_mul_of_nonneg_right h hu, mul_le_mul_of_nonneg_left hu1 hg.le]
    exact (mul_nonpos_of_nonneg_of_nonpos (by nlinarith) (sub_nonpos.mpr hh)).trans
      (div_nonneg (by nlinarith) hb.le)
  · have hk : 0 < a*z-g z := by linarith
    have hd := large_disc hab hz (lt_of_not_ge h)
    unfold disc at hd
    rw [show (1-u^2)*(a*z*u/(1+u)-g z) =
        a*z*u - (a*z-g z)*u^2 - g z by field_simp; ring]
    rw [le_div_iff₀ hb]
    apply le_of_mul_le_mul_left _ (show 0 < 4*(a*z-g z) by positivity)
    linarith only [hd, mul_nonneg hb.le (sq_nonneg (2*(a*z-g z)*u-a*z))]

/-- Eliminates the count p and the outside degree r² without differentiating in p. -/
theorem reserve {p r m t : ℝ} (hp : 1 ≤ p) (hp3 : p ≤ 3)
    (hr : 0 < r) (ht : 0 < t) (hm : t ≤ m) :
    g (m/t) / m ≤ 2 / (r*t) + ((r^2-p)/r - 1)/(p*m) := by
  let z := m/t
  have hp0 : 0 < p := by linarith
  have hm0 : 0 < m := ht.trans_le hm
  have hz : 1 ≤ z := (one_le_div ht).mpr hm
  have hy := g_lower hz
  have yh : (3*g z+1)^2 = 12*(2*z-1) := by
    unfold g
    linarith [Real.sq_sqrt (show 0 ≤ 6*z-3 by linarith)]
  have hpg : 0 ≤ p * (g z)^2 - 1/3 := by
    nlinarith [mul_le_mul_of_nonneg_right hp (sq_nonneg (g z))]
  have hd : 0 ≤ 4*p*(2*z-1) - (1+p*g z)^2 := by
    have he := congrArg (fun y ↦ p*y) yh
    linarith only [he, mul_nonneg (sub_nonneg.mpr hp3) hpg]
  have hh : r*p*g z ≤ r^2 + p*(2*z-1) - r := by
    linarith only [hd,sq_nonneg (2*r-(1+p*g z))]
  calc
    g (m/t) / m ≤ (r^2 + p*(2*z-1) - r)/(r*p*m) := by
      rw [div_le_div_iff₀ hm0 (by positivity)]
      change g z * (r*p*m) ≤ _
      linarith only [mul_le_mul_of_nonneg_right hh hm0.le]
    _ = _ := by unfold z; field_simp; ring

/-- The three path positions. B is 72 at the two positions next to the ends. -/
def Profile (s w B : ℝ) : Prop :=
  (s=1 ∧ 2*w=√2 ∧ B=120) ∨
  (s=√2 ∧ ((w=1 ∧ B=120) ∨ (2*w=1+√2 ∧ B=72)))

private theorem profile_bounds {s w B t : ℝ} (shape : Profile s w B)
    (ht : 0 < t) (hnew : s^2+1 ≤ t^2) :
    0 < s ∧ 2 ≤ t^2 ∧ 0 < B ∧ 2*w ≤ 4/5*(t+s) ∧
    ∃ a, Parameters a B ∧ 2*w ≤ a*s := by
  have hr : (7:ℝ)/5 ≤ √2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have hu : √(2:ℝ) ≤ 10/7 := by
    rw [Real.sqrt_le_iff]
    norm_num
  rcases shape with ⟨rfl,hw,rfl⟩ | ⟨rfl,hs⟩
  · have h : 7/5 ≤ t := by nlinarith
    refine ⟨by norm_num,by linarith,by norm_num,by linarith,10/7,Or.inl ⟨rfl,rfl⟩,by linarith⟩
  · rw [Real.sq_sqrt (by norm_num)] at hnew
    have h : 17/10 ≤ t := by nlinarith
    rcases hs with ⟨rfl,rfl⟩ | ⟨hw,rfl⟩
    · exact ⟨by positivity,by linarith,by norm_num,by linarith,10/7,Or.inl ⟨rfl,rfl⟩,by linarith⟩
    · exact ⟨by positivity,by linarith,by norm_num,by linarith,12/7,Or.inr ⟨rfl,rfl⟩,by linarith⟩

/-- The local expense inequality, multiplied by the number of incident edges. -/
theorem charge {s t m w B : ℝ} (shape : Profile s w B) (ht : 0 < t)
    (hnew : s^2 + 1 ≤ t^2) (hm : t ≤ m) :
    (t^2-s^2) * (m * (2*w/(t*(t+s))) - g (m/t)) ≤ (m^2-2)/B := by
  obtain ⟨hs,ht2,hb,hw,a,hab,ha⟩ := profile_bounds shape ht hnew
  have hm0 := ht.trans_le hm
  have hts : 0 < t+s := by linarith
  have hdiff : 0 ≤ t^2-s^2 := by linarith
  let z := m/t
  have hz : 1 ≤ z := (one_le_div ht).mpr hm
  have hz0 : 0 < z := by linarith
  have he : m * (2*w/(t*(t+s))) = z * (2*w/(t+s)) := by
    unfold z
    field_simp
  rw [he]
  change (t^2-s^2)*(z*(2*w/(t+s)) - g z) ≤ _
  by_cases h2 : z ≤ 2
  · have h : z * (2*w/(t+s)) ≤ g z := by
      have h' := mul_le_mul_of_nonneg_left ((div_le_iff₀ hts).mpr hw) hz0.le
      linarith only [h', small_g hz h2]
    exact (mul_nonpos_of_nonneg_of_nonpos hdiff (sub_nonpos.mpr h)).trans
      (div_nonneg (by nlinarith) hb.le)
  · let u := s/t
    have hu : 0 ≤ u := (div_pos hs ht).le
    have hu1 : u ≤ 1 := (div_le_one ht).mpr (by nlinarith)
    have hf := scaled_loss hab hb (le_of_not_ge h2) hu hu1
    have hscl : z*(2*w/(t+s)) ≤ a*z*u/(1+u) := by
      calc
        _ ≤ z*(a*s/(t+s)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ha hts.le) hz0.le
        _ = _ := by
          unfold u
          rw [show 1 + s/t = (t+s)/t by field_simp]
          field_simp
    calc
      _ ≤ (t^2-s^2)*(a*z*u/(1+u) - g z) :=
        mul_le_mul_of_nonneg_left (sub_le_sub hscl (le_refl _)) hdiff
      _ = t^2 * ((1-u^2)*(a*z*u/(1+u)-g z)) := by
        rw [← mul_assoc, show t^2*(1-u^2) = t^2-s^2 by unfold u; field_simp]
      _ ≤ t^2*((z^2-1)/B) := mul_le_mul_of_nonneg_left hf (sq_nonneg t)
      _ = (m^2-t^2)/B := by unfold z; field_simp
      _ ≤ (m^2-2)/B := div_le_div_of_nonneg_right (sub_le_sub_left ht2 _) hb.le

theorem incidence {p r s t m w B : ℝ} (shape : Profile s w B)
    (hp : 1 ≤ p) (hp3 : p ≤ 3) (hr : 0 < r) (ht : 0 < t)
    (hnew : s^2 + 1 ≤ t^2) (hm : t ≤ m) :
    2*w/(t*(t+s)) - (2/(r*t) + ((r^2-p)/r - 1)/(p*m)) ≤
      (m^2-2)/(B*m*(t^2-s^2)) := by
  have hb := (profile_bounds shape ht hnew).2.2.1
  have hm0 := ht.trans_le hm
  have hdiff : 0 < t^2-s^2 := by linarith
  have h₁ := (le_div_iff₀ hb).mp (charge shape ht hnew hm)
  have h₂ := (div_le_iff₀ hm0).mp (reserve hp hp3 hr ht hm)
  rw [le_div_iff₀ (by positivity)]
  linarith only [h₁, mul_le_mul_of_nonneg_left h₂ (mul_pos hb hdiff).le]

#print axioms incidence
end
end DiameterGap
