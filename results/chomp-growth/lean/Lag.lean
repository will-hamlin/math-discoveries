import Ranks

/-! Upper bound on the change in total weight. A finite row has equal
numbers of unmatched source and destination dates. All dates on such
a row are close enough that their weights differ by a bounded factor. -/

namespace Chomp.Scale
open Finset
open scoped Classical
noncomputable section

theorem Cpos : 0 < C := by norm_num [C]
theorem Cone : 1 ≤ C := by norm_num [C]
theorem Csq : 0 ≤ C^2 - 1 := by norm_num [C]

variable {k r N t u : ℕ}

theorem uniform_sum {s t : Finset ℕ} {f g : ℕ → ℚ}
    (eq : s.card = t.card) (h : ∀ i ∈ s, ∀ j ∈ t, f i ≤ g j) :
    ∑ i ∈ s, f i ≤ ∑ j ∈ t, g j := by
  by_cases ne : s.Nonempty
  · obtain ⟨i, hi, m⟩ := exists_max_image s f ne
    calc
      _ ≤ ∑ _j ∈ s, f i := sum_le_sum m
      _ = ∑ _j ∈ t, f i := by rw [sum_const, sum_const, eq]
      _ ≤ _ := sum_le_sum (h i hi)
  have a := not_nonempty_iff_eq_empty.mp ne
  have b : t = ∅ := card_eq_zero.mp (by rw [← eq,a]; rfl)
  simp [a,b]

variable {b c : ℚ}

def ratio (k r : ℕ) := height k (D r) / height k r

theorem ratio_facts (hk : 0 < k) (r : ℕ) :
    1 ≤ ratio k r ∧ ratio k r ≤ 2 ∧ ratio k r * height k r = height k (D r) := by
  have hp := hpos hk r
  unfold ratio
  exact ⟨(le_div_iff₀ hp).mpr (by rw [one_mul]; exact hmono (diagonal_gt r).le),
    (div_le_iff₀ hp).mpr (twice hk r),div_mul_cancel₀ _ hp.ne'⟩

theorem cap_bound (hk : 0 < k) (N r : ℕ) : cap k N r ≤ mass k r := by
  by_cases h : r ≤ N
  · have sub : slots N r ⊆ Ico r N := by
      intro i hi
      obtain ⟨u,l,_⟩ := slot_mem.mp hi
      exact mem_Ico.mpr ⟨l.le,u⟩
    exact (sum_le_sum_of_subset_of_nonneg (f := w k) sub (fun i _ _ => (wpos hk i).le)).trans
      ((le_of_eq (telescope h)).trans (sub_le_self _ (mpos hk _).le))
  · have eq : slots N r = ∅ := by
      ext i
      simp only [slot_mem,notMem_empty,iff_false]
      omega
    unfold cap
    rw [eq,sum_empty]
    exact (mpos hk _).le

theorem weight_ratio (hk : 0 < k) (finite : Retires r)
    (ht : t ∈ slots N r) (hu : u ∈ slots N r) :
    w k t ≤ ratio k r ^ 2 * w k u := by
  obtain ⟨p,a⟩ := finite
  obtain ⟨rt,_⟩ := slot_height a ht
  obtain ⟨_,up⟩ := slot_height a hu
  obtain ⟨lo,_,eq⟩ := ratio_facts hk r
  have rp : 0 ≤ ratio k r := by linarith
  have small : height k u ≤ ratio k r * height k t := by
    calc
      _ ≤ height k (D r) := hmono (by have := future_freeze a; omega)
      _ = _ := eq.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (hmono rt.le) rp
  have step : height k u + 1 ≤ ratio k r * (height k t + 1) := by linarith
  have pt := hpos hk t
  have pu := hpos hk u
  have h := mul_le_mul small step (by positivity) (by positivity)
  rw [formula hk, formula hk]
  field_simp
  nlinarith only [h]

theorem adjust (hk : 0 < k) (sl : Slope c b) {x : ℚ}
    (nn : 0 ≤ x) (ub : x ≤ mass k r) :
    (ratio k r ^ 2 - 1) * x ≤ (C^2 - 1) * x + 8 * delta c k r * w k r := by
  have dp := dnn c k r
  have hp := hpos hk r
  have hu := hunit hk r
  obtain ⟨lo,hi,eq⟩ := ratio_facts hk r
  have diff : (ratio k r - C) ≤ delta c k r / height k r := by
    rw [le_div_iff₀ hp]
    linarith only [eq,dupper c k r,mul_le_mul_of_nonneg_right sl.2.1 hp.le]
  have sq : ratio k r ^ 2 - C^2 ≤ 4 * (delta c k r / height k r) := by
    have ch : C ≤ 2 := by norm_num [C]
    have sm : 0 ≤ ratio k r + C := by linarith [Cpos]
    have mx : ratio k r + C ≤ 4 := by linarith
    have dh := mul_le_mul diff mx sm (div_nonneg dp hp.le)
    nlinarith only [dh]
  have tail : mass k r ≤ 2 * height k r * w k r := by
    rw [formula hk]
    unfold mass
    field_simp
    linarith only [hu]
  have hx : 4 * (delta c k r / height k r) * x ≤ 8 * delta c k r * w k r := by
    calc
      _ ≤ 4 * (delta c k r / height k r) * (2 * height k r * w k r) :=
        mul_le_mul_of_nonneg_left (ub.trans tail) (by positivity)
      _ = _ := by field_simp; ring
  linarith only [mul_le_mul_of_nonneg_right sq nn,hx]

theorem row_cost (hk : 0 < k) (sl : Slope c b) (N r : ℕ) :
    (if Retires r then sources k (row N r) - targets k (row N r) else 0) ≤
      (C^2-1) * (cap k N r - sources k (row N r)) + 8 * delta c k r * w k r := by
  by_cases fin : Retires r
  · rw [if_pos fin]
    have left : 0 ≤ sources k (row N r) := sum_nonneg (fun e _ => (wpos hk e.1).le)
    apply le_trans _ (adjust hk sl (sub_nonneg.mpr (row_spent hk N r))
      ((sub_le_self _ left).trans (cap_bound hk N r)))
    obtain ⟨src,dst,co⟩ := row_sums k N r
    let used := (row N r).image Prod.fst
    let landed := (row N r).image Prod.snd
    have a := src_sub N r
    have b := dst_sub N r
    have count : (slots N r \ landed).card = (slots N r \ used).card := by
      rw [card_sdiff_of_subset b, card_sdiff_of_subset a, co]
    have ub : (∑ i ∈ slots N r \ landed, w k i) ≤
        ∑ j ∈ slots N r \ used, ratio k r ^ 2 * w k j := by
      apply uniform_sum count
      intro i hi j hj
      exact weight_ratio hk fin (mem_sdiff.mp hi).1 (mem_sdiff.mp hj).1
    rw [← mul_sum] at ub
    have eq1 : (∑ i ∈ slots N r \ used, w k i) + sources k (row N r) = cap k N r := by
      rw [src]
      exact sum_sdiff a
    have eq2 : (∑ i ∈ slots N r \ landed, w k i) + targets k (row N r) = cap k N r := by
      rw [dst]
      exact sum_sdiff b
    rw [show (∑ i ∈ slots N r \ used, w k i) = cap k N r - sources k (row N r) by
      linarith only [eq1]] at ub
    linarith only [ub,eq2]
  · rw [if_neg fin]
    exact add_nonneg (mul_nonneg Csq (sub_nonneg.mpr (row_spent hk N r)))
      (mul_nonneg (mul_nonneg (by norm_num) (dnn _ _ _)) (wpos hk _).le)

theorem lag_upper (hk : 0 < k) (sl : Slope c b) (N : ℕ) :
    sources k (short N) - targets k (short N) ≤
      (C^2-1) * (X k N - sources k (edges N)) + 8 * E c k N := by
  rw [← diff_short]
  have h := sum_le_sum (s := range N) (fun r _ => row_cost hk sl N r)
  rw [sum_add_distrib,← mul_sum,sum_sub_distrib,rows_total] at h
  simp only [mul_assoc,←mul_sum] at h
  exact h.trans (add_le_add_left (mul_le_mul_of_nonneg_left
    (sub_le_sub (slot_budget hk N) (le_refl _)) Csq) _)

end
end Chomp.Scale
