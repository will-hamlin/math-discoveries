import Cazenave.Algebra

/-! Scalar estimates for charging edges after deletion of a maximum-degree vertex. -/
namespace RandicGap.Removal
open Real
noncomputable section

def coeff (D : ℝ) : ℝ :=
  if D ≤ 1 + √2 then D^2/6 else D - D/(√2+1) - √2/(D+1)

variable {D a b x y α T s R : ℝ}

private theorem two_lt_six : (1+√(2:ℝ))^2 < 6 := by
  have h : √(2:ℝ) < 3/2 := by
    rw [Real.sqrt_lt (by norm_num) (by norm_num)]
    norm_num
  nlinarith only [h,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]

theorem coeff_large (h : 1+√2 < D) : 1 < coeff D := by
  have hd : 0 < D := by linarith [Real.sqrt_nonneg 2]
  rw [coeff, if_neg (not_le.mpr h)]
  have ht := mul_pos (sub_pos.mpr h) (show 0 < √2*D+√2+1 by positivity)
  have hq := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  field_simp
  nlinarith only [ht,hq,congrArg (fun k ↦ k*D) hq]

theorem coeff_pos (hd : 2 ≤ D) : 0 < coeff D := by
  rcases le_or_gt D (1+√2) with h|h
  · rw [coeff,if_pos h]
    have : 0 < D := by linarith
    positivity
  · linarith [coeff_large h]

theorem coeff_card (hs : 6 ≤ s) (hD : D^2 ≤ s) :
    D^2 ≤ s*coeff D := by
  rcases le_or_gt D (1+√2) with h|h
  · rw [coeff,if_pos h]
    linarith only [mul_le_mul_of_nonneg_right hs (sq_nonneg D)]
  · linarith only [hD,mul_le_mul_of_nonneg_left (coeff_large h).le (by linarith : 0 ≤ s)]

theorem coeff_card_eq (hd : 6 ≤ D^2) (hp : 0 < D) : 1 < coeff D := by
  apply coeff_large
  by_contra! h
  have hu := pow_le_pow_left₀ hp.le h 2
  linarith only [hu,two_lt_six,hd]

private theorem boundary (hd : 2 ≤ D) (ha : √2 ≤ a) (hat : a ≤ D) :
    coeff D + D/(a+1) + a/(D+1) ≤ D := by
  have hp : 0 < D := by linarith
  have hpa : 0 < a := lt_of_lt_of_le (by positivity) ha
  rcases le_or_gt D (1+√2) with h|h
  · have u : D/(a+1)+a/(D+1) ≤ 2*D/(D+1) := by
      field_simp
      nlinarith only [mul_nonneg (sub_nonneg.mpr hat) (show 0 ≤ a+1-D by linarith)]
    have w : D^2/6 + 2*D/(D+1) ≤ D := by
      have h3 : D ≤ 3 := by
        have : √(2:ℝ) ≤ 2 := by norm_num
        linarith
      field_simp
      nlinarith only [mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr h3)]
    rw [coeff, if_pos h]
    linarith
  · have u : D/(a+1)+a/(D+1) ≤ D/(√2+1)+√2/(D+1) := by
      have hh : 0 ≤ D*(D+1)-(a+1)*(√2+1) := by
        nlinarith only [mul_le_mul_of_nonneg_right hat (show 0 ≤ √2+1 by positivity),
          mul_le_mul_of_nonneg_right h.le (show 0 ≤ D+1 by positivity)]
      field_simp
      linarith only [mul_nonneg (sub_nonneg.mpr ha) hh]
    rw [coeff, if_neg (not_le.mpr h)]
    linarith

private theorem ordered (hd : 2 ≤ D) (ha : √2 ≤ a) (hab : a ≤ b) (hb : b ≤ D) :
    coeff D + b/(a+1) + a/(b+1) ≤ D := by
  have hp : 0 < D := by linarith
  have hpa : 0 < a := lt_of_lt_of_le (by positivity) ha
  have hpb := hpa.trans_le hab
  have u : b/(a+1)+a/(b+1) ≤ D/(a+1)+a/(D+1) := by
    have hu : 0 ≤ (b+1)*(D+1)-a*(a+1) := by
      have := mul_le_mul (show a ≤ b+1 by linarith) (show a+1 ≤ D+1 by linarith)
        (by positivity : 0 ≤ a+1) (by positivity : 0 ≤ b+1)
      linarith only [this]
    field_simp
    linarith only [mul_nonneg (sub_nonneg.mpr hb) hu]
  linarith only [u,boundary hd ha (hab.trans hb)]

theorem pair (hd : 2 ≤ D) (ha : √2 ≤ a) (haD : a ≤ D) (hb : √2 ≤ b) (hbD : b ≤ D) :
    coeff D + b/(a+1) + a/(b+1) ≤ D := by
  rcases le_total a b with h|h
  · exact ordered hd ha h hbD
  · linarith only [ordered hd hb h haD]

def tax (x a : ℝ) : ℝ := 1/x - 1/(a+1)

theorem edge (hd : 2 ≤ D) (hx : 0 < x) (hy : 0 < y)
    (hxa : x ≤ a) (hyb : y ≤ b) (ha : √2 ≤ a) (haD : a ≤ D) (hb : √2 ≤ b) (hbD : b ≤ D)
    {A B : ℝ} (hA : a ≤ A) (hB : b ≤ B) :
    tax x a + tax y b + coeff D * (1/A * (1/B)) ≤ D * (1/x * (1/y)) := by
  have hp : 0 < D := by linarith
  have hpa := hx.trans_le hxa
  have hpb := hy.trans_le hyb
  have hav := hpa.trans_le hA
  have hbv := hpb.trans_le hB
  have hm : coeff D * (1/A * (1/B)) ≤ coeff D * (1/a * (1/b)) := by
    have hc := coeff_pos hd
    gcongr
  have h1 : D * (1/a * (1/b)) - 1/a - 1/b ≤ D * (1/x * (1/y)) - 1/x - 1/y := by
    have H := mul_le_mul (show D/a - 1 ≤ D/x - 1 by gcongr)
      (show D/b - 1 ≤ D/y - 1 by gcongr) (sub_nonneg.mpr ((one_le_div hpb).mpr hbD))
      (sub_nonneg.mpr ((one_le_div hx).mpr (hxa.trans haD)))
    apply le_of_mul_le_mul_left _ hp
    simp only [div_eq_mul_inv] at H ⊢
    linarith only [H]
  have h2 : 1/a - 1/(a+1) + (1/b - 1/(b+1)) + coeff D * (1/a * (1/b)) ≤
      D * (1/a * (1/b)) := by
    have h := pair hd ha haD hb hbD
    field_simp at h ⊢
    linarith only [h]
  unfold tax
  linarith only [h1,h2,hm]

theorem neighbor_tax (hx : 0 < x) :
    2 = 2 / x + 2 * (x^2 - 1) * tax x x := by
  unfold tax
  field_simp
  ring

theorem outside_tax (hx : 1 ≤ x) (ha : x ≤ a) (hs : 1 < a) :
    1 < 2 * x^2 * tax x a := by
  have hp : 0 < x := by linarith
  have hap : 0 < a := by linarith
  have h := mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr ha)
  unfold tax
  field_simp
  linarith only [hs, h]

theorem finish (hd : 2 ≤ D) (hs : 6 ≤ s) (hD : D^2 ≤ s) (ht : 0 < T)
    (hr : s + D^2 + coeff D*T ≤ 2*D*R)
    (he : D^2 < s → s + D^2 + coeff D*T < 2*D*R) :
    s + T < R^2 := by
  have hdp : 0 < D := by linarith
  have hsp : 0 < s := by linarith
  have hcp := coeff_pos hd
  have h0 : 0 < s + D^2 + coeff D*T := by positivity
  have h1 := coeff_card hs hD
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 4*D^2 by positivity)
  rcases hD.eq_or_lt with eq | lt
  · have hlarge := coeff_card_eq (eq.symm ▸ hs) hdp
    have hstrict : D^2 < s*coeff D := by
      linarith only [eq,mul_lt_mul_of_pos_left hlarge hsp]
    linarith only [pow_le_pow_left₀ h0.le hr 2, sq_nonneg (s-D^2-coeff D*T),
      mul_lt_mul_of_pos_right hstrict ht]
  · linarith only [pow_lt_pow_left₀ (he lt) h0.le (by norm_num : (2:ℕ) ≠ 0),
      sq_nonneg (s-D^2-coeff D*T),mul_le_mul_of_nonneg_right h1 ht.le]

end
end RandicGap.Removal
