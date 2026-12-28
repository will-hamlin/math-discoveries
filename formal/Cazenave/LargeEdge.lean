import Cazenave.Incidence

/-! Per-incidence accounting with four possible contacts. A smaller
reserve lets the same affine estimate handle all three path positions. -/
namespace RadiusGap.Large
open Real
open DiameterGap (Profile)
noncomputable section
set_option maxHeartbeats 1400000

def g (z : ℝ) : ℝ := √(2*z-1) - 23/100
def denominator (b : ℝ) : ℝ := if b = 72 then 50 else 100

private def disc (a B z y : ℝ) : ℝ :=
  4 * (a*z-y) * (z^2-3/2) - B * (a*z-2*y)^2

private def Parameters (a B : ℝ) : Prop :=
  (a=10/7 ∧ B=100) ∨ (a=12/7 ∧ B=50)

private theorem ordinary_disc (h : ℝ) (hh : 3/2 ≤ h) :
    0 ≤ disc (10/7) 100 ((h^2+1)/2) (h-23/100) := by
  by_cases h4 : h ≤ 4
  · have h₁ := sub_nonneg.mpr hh
    have h₂ := sub_nonneg.mpr h4
    apply nonneg_of_mul_nonneg_right _ (show 0 < (19140625 : ℝ) by norm_num)
    rw [show 19140625 * disc (10/7) 100 ((h^2+1)/2) (h-23/100) =
      19669712 * (h-3/2) ^ 6 +
      80328512 * (h-3/2) ^ 5 * (4-h) +
      237831480 * (h-3/2) ^ 4 * (4-h) ^ 2 +
      223377040 * (h-3/2) ^ 3 * (4-h) ^ 3 +
      66148555 * (h-3/2) ^ 2 * (4-h) ^ 4 +
      6273872 * (h-3/2) * (4-h) ^ 5 +
      1552 * (4-h) ^ 6 by unfold disc; ring]
    positivity
  · have h₁ := sub_nonneg.mpr (le_of_not_ge h4)
    apply nonneg_of_mul_nonneg_right _ (show 0 < (4900 : ℝ) by norm_num)
    rw [show 4900 * disc (10/7) 100 ((h^2+1)/2) (h-23/100) =
      3500 * (h-4) ^ 6 +
      79100 * (h-4) ^ 5 +
      503627 * (h-4) ^ 4 +
      1272232 * (h-4) ^ 3 +
      1312346 * (h-4) ^ 2 +
      942244 * (h-4) +
      1229357 by unfold disc; ring]
    positivity

private theorem special_disc (h : ℝ) (hh : 3/2 ≤ h) :
    0 ≤ disc (12/7) 50 ((h^2+1)/2) (h-23/100) := by
  by_cases h4 : h ≤ 4
  · have h₁ := sub_nonneg.mpr hh
    have h₂ := sub_nonneg.mpr h4
    apply nonneg_of_mul_nonneg_right _ (show 0 < (19140625 : ℝ) by norm_num)
    rw [show 19140625 * disc (12/7) 50 ((h^2+1)/2) (h-23/100) =
      45844784 * (h-3/2) ^ 6 +
      43730944 * (h-3/2) ^ 5 * (4-h) +
      75847560 * (h-3/2) ^ 4 * (4-h) ^ 2 +
      92518480 * (h-3/2) ^ 3 * (4-h) ^ 3 +
      36937135 * (h-3/2) ^ 2 * (4-h) ^ 4 +
      6279304 * (h-3/2) * (4-h) ^ 5 +
      305499 * (4-h) ^ 6 by unfold disc; ring]
    positivity
  · have h₁ := sub_nonneg.mpr (le_of_not_ge h4)
    apply nonneg_of_mul_nonneg_right _ (show 0 < (4900 : ℝ) by norm_num)
    rw [show 4900 * disc (12/7) 50 ((h^2+1)/2) (h-23/100) =
      4200 * (h-4) ^ 6 +
      95900 * (h-4) ^ 5 +
      743727 * (h-4) ^ 4 +
      2761832 * (h-4) ^ 3 +
      5448646 * (h-4) ^ 2 +
      5783444 * (h-4) +
      2865299 by unfold disc; ring]
    positivity

private theorem large_disc {a B z : ℝ} (hab : Parameters a B)
    (hz : 5/3 ≤ z) : 0 ≤ disc a B z (g z) := by
  let h := √(2*z-1)
  have h3 : 3/2 ≤ h := by
    unfold h
    rw [Real.le_sqrt (by norm_num) (by linarith)]
    linarith
  have he : z = (h^2+1)/2 := by
    unfold h
    linarith [Real.sq_sqrt (show 0 ≤ 2*z-1 by linarith)]
  have hg : g z = h-23/100 := rfl
  rw [hg,he]
  rcases hab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ordinary_disc h h3
  · exact special_disc h h3

private theorem g_lower {z : ℝ} (hz : 1 ≤ z) : 77/100 ≤ g z := by
  have h : 1 ≤ √(2*z-1) := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]
    linarith
  unfold g
  linarith

private theorem small_g {z : ℝ} (hz : 1 ≤ z) (h2 : z ≤ 5/3) :
    77/100 * z ≤ g z := by
  have h : 77/100*z + 23/100 ≤ √(2*z-1) := by
    rw [Real.le_sqrt (by linarith) (by linarith)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr h2)]
  unfold g
  linarith

private theorem scaled_loss {a B z u : ℝ} (hab : Parameters a B)
    (hb : 0 < B) (hz : 5/3 ≤ z) (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    (1-u^2) * (a*z*u/(1+u) - g z) ≤ (z^2-3/2)/B := by
  have hg : 0 < g z := by linarith [g_lower (show 1 ≤ z by linarith)]
  have hu0 : 0 < 1 + u := by linarith
  by_cases h : a*z ≤ 2*g z
  · have hh : a*z*u/(1+u) ≤ g z := by
      rw [div_le_iff₀ hu0]
      linarith [mul_le_mul_of_nonneg_right h hu, mul_le_mul_of_nonneg_left hu1 hg.le]
    exact (mul_nonpos_of_nonneg_of_nonpos (by nlinarith) (sub_nonpos.mpr hh)).trans
      (div_nonneg (by nlinarith) hb.le)
  · have hk : 0 < a*z-g z := by linarith
    have hd := large_disc hab hz
    unfold disc at hd
    rw [show (1-u^2)*(a*z*u/(1+u)-g z) =
        a*z*u - (a*z-g z)*u^2 - g z by field_simp; ring]
    rw [le_div_iff₀ hb]
    apply le_of_mul_le_mul_left _ (show 0 < 4*(a*z-g z) by positivity)
    linarith only [hd, mul_nonneg hb.le (sq_nonneg (2*(a*z-g z)*u-a*z))]

/-- Eliminates the count p and the outside degree r² without differentiating in p. -/
theorem reserve {p r m t : ℝ} (hp : 1 ≤ p) (hp4 : p ≤ 4)
    (hr : 0 < r) (ht : 0 < t) (hm : t ≤ m) :
    g (m/t) / m ≤ 2 / (r*t) + ((r^2-p)/r - 23/25)/(p*m) := by
  let z := m/t
  have hp0 : 0 < p := by linarith
  have hm0 : 0 < m := ht.trans_le hm
  have hz : 1 ≤ z := (one_le_div ht).mpr hm
  have hy := g_lower hz
  have yh : (4*g z+23/25)^2 = 16*(2*z-1) := by
    unfold g
    linarith [Real.sq_sqrt (show 0 ≤ 2*z-1 by linarith)]
  have hpg : 0 ≤ p * (g z)^2 - (23/25)^2/4 := by
    nlinarith [mul_le_mul_of_nonneg_right hp (sq_nonneg (g z))]
  have hd : 0 ≤ 4*p*(2*z-1) - (23/25+p*g z)^2 := by
    have he := congrArg (fun y ↦ p*y) yh
    linarith only [he, mul_nonneg (sub_nonneg.mpr hp4) hpg]
  have hh : r*p*g z ≤ r^2 + p*(2*z-1) - 23/25*r := by
    linarith only [hd,sq_nonneg (2*r-(23/25+p*g z))]
  calc
    g (m/t) / m ≤ (r^2 + p*(2*z-1) - 23/25*r)/(r*p*m) := by
      rw [div_le_div_iff₀ hm0 (by positivity)]
      change g z * (r*p*m) ≤ _
      linarith only [mul_le_mul_of_nonneg_right hh hm0.le]
    _ = _ := by unfold z; field_simp; ring

theorem denom_pos (B : ℝ) : 0 < denominator B := by unfold denominator; split <;> norm_num

private theorem profile_bounds {s w B t : ℝ} (shape : Profile s w B)
    (ht : 0 < t) (hnew : s^2+1 ≤ t^2) :
    0 < s ∧ 2 ≤ t^2 ∧ 2*w ≤ 77/100*(t+s) ∧
    ∃ a, Parameters a (denominator B) ∧ 2*w ≤ a*s := by
  have hr : (141:ℝ)/100 ≤ √2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have hu : √(2:ℝ) ≤ 142/100 := by
    rw [Real.sqrt_le_iff]
    norm_num
  rcases shape with ⟨rfl,hw,rfl⟩ | ⟨rfl,hs⟩
  · have h : 14/10 ≤ t := by nlinarith
    exact ⟨by norm_num,by linarith,by linarith,10/7,
      Or.inl ⟨rfl,by norm_num [denominator]⟩,by linarith⟩
  · rw [Real.sq_sqrt (by norm_num)] at hnew
    have h : 173/100 ≤ t := by nlinarith
    rcases hs with ⟨rfl,rfl⟩ | ⟨hw,rfl⟩
    · exact ⟨by positivity,by linarith,by linarith,10/7,
        Or.inl ⟨rfl,by norm_num [denominator]⟩,by linarith⟩
    · exact ⟨by positivity,by linarith,by linarith,12/7,
        Or.inr ⟨rfl,by norm_num [denominator]⟩,by linarith⟩

/-- The local expense inequality, multiplied by the number of incident edges. -/
theorem charge {s t m w B : ℝ} (shape : Profile s w B) (ht : 0 < t)
    (hnew : s^2 + 1 ≤ t^2) (hm : t ≤ m) (hm3 : 3 ≤ m^2) :
    (t^2-s^2) * (m * (2*w/(t*(t+s))) - g (m/t)) ≤ (m^2-3)/denominator B := by
  obtain ⟨hs,ht2,hw,a,hab,ha⟩ := profile_bounds shape ht hnew
  have hb := denom_pos B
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
  by_cases h2 : z ≤ 5/3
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
      _ ≤ t^2*((z^2-3/2)/denominator B) := mul_le_mul_of_nonneg_left hf (sq_nonneg t)
      _ = (m^2-3/2*t^2)/denominator B := by unfold z; field_simp
      _ ≤ (m^2-3)/denominator B := div_le_div_of_nonneg_right (by linarith) hb.le

theorem incidence {p r s t m w B : ℝ} (shape : Profile s w B)
    (hp : 1 ≤ p) (hp4 : p ≤ 4) (hr : 0 < r) (ht : 0 < t)
    (hnew : s^2 + 1 ≤ t^2) (hm : t ≤ m) (hm3 : 3 ≤ m^2) :
    2*w/(t*(t+s)) - (2/(r*t) + ((r^2-p)/r - 23/25)/(p*m)) ≤
      (m^2-3)/(denominator B*m*(t^2-s^2)) := by
  have hb := denom_pos B
  have hm0 := ht.trans_le hm
  have hdiff : 0 < t^2-s^2 := by linarith
  have h₁ := (le_div_iff₀ hb).mp (charge shape ht hnew hm hm3)
  have h₂ := (div_le_iff₀ hm0).mp (reserve hp hp4 hr ht hm)
  rw [le_div_iff₀ (by positivity)]
  linarith only [h₁, mul_le_mul_of_nonneg_left h₂ (mul_pos hb hdiff).le]

#print axioms incidence
end
end RadiusGap.Large
