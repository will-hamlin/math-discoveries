import Cazenave.Bands

/-! A bound for overlapping windows using only the square
(m - 2√x)² ≥ 0 and two translates of a shorter window. -/
namespace RadiusGap.Large
open SimpleGraph Finset Real DiameterGap RandicGap
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000

def density (y : ℝ) : ℝ := y / √(3+y)

theorem density_nonneg {y : ℝ} (hy : 0 ≤ y) : 0 ≤ density y :=
  div_nonneg hy (sqrt_nonneg _)

theorem density_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : density x ≤ density y := by
  have hy := hx.trans hxy
  have h : √(3+x) ≤ √(3+y) := Real.sqrt_le_sqrt (by linarith)
  have hh := mul_nonneg (sub_nonneg.mpr h)
    (show 0 ≤ √(3+x)*√(3+y)+3 by positivity)
  unfold density
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [hh,
    congrArg (fun r ↦ r*√(3+y)) (Real.sq_sqrt (show 0 ≤ 3+x by positivity)),
    congrArg (fun r ↦ r*√(3+x)) (Real.sq_sqrt (show 0 ≤ 3+y by positivity))]

theorem density_subadd {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    density (x+y) ≤ density x + density y := by
  unfold density
  rw [add_div]
  exact add_le_add (div_le_div_of_nonneg_left hx (by positivity) (Real.sqrt_le_sqrt (by linarith)))
    (div_le_div_of_nonneg_left hy (by positivity) (Real.sqrt_le_sqrt (by linarith)))

theorem density_sqrt {x : ℝ} (hx : 0 ≤ x) : density x ≤ √x := by
  unfold density
  rw [div_le_iff₀ (by positivity)]
  exact (Real.mul_self_sqrt hx).symm.le.trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (sqrt_nonneg _))

theorem density_charge {x m : ℝ} (hx : 0 ≤ x) (hm : 0 < m) (h : m ≤ √(3+x)) :
    m^2-3 ≤ m*density x := by
  rw [density,← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ m*√(3+x)+3 by positivity),
    congrArg (fun r ↦ m*r) (Real.sq_sqrt (show 0 ≤ 3+x by positivity))]

private theorem basic {m x : ℝ} (hm : 0 < m) (hx : 0 ≤ x) :
    1/√(3+x) ≤ 1/m + m/(4*(3+x)) := by
  have h0 : 0 < 3+x := by positivity
  have he : 1/√(3+x) = √(3+x)/(3+x) := by
    rw [div_eq_div_iff (Real.sqrt_pos.mpr h0).ne' h0.ne',Real.mul_self_sqrt h0.le,one_mul]
  rw [he]
  field_simp
  linarith only [sq_nonneg (m-2*√(3+x)),Real.sq_sqrt h0.le]

private theorem averaged {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) :
    x*(√(3+y)/(4*(3+x))) ≤ density y / 4 := by
  have hy := hx.trans h
  rw [density]
  field_simp
  linarith only [h,congrArg (fun t ↦ x*t) (Real.sq_sqrt (show 0 ≤ 3+y by positivity))]

variable {V : Type*} (X : Finset V) (l : V → ℤ)

def window (j : ℤ) := density (pop X l 3 j)
def support := X.biUnion fun v ↦ Icc (l v-3) (l v+3)
def windows := ∑ i ∈ support X l, window X l i

theorem window_nonneg (j : ℤ) : 0 ≤ window X l j := density_nonneg (pop_nonneg ..)

theorem window_upper (j : ℤ) : window X l j ≤ √(X.card:ℝ) :=
  (density_sqrt (pop_nonneg ..)).trans (Real.sqrt_le_sqrt (pop_le_card ..))

theorem sum_windows (I : Finset ℤ) :
    (∑ j ∈ I, window X l j) ≤ windows X l := by
  let J := support X l
  have h : (∑ j ∈ I ∪ J, window X l j) = windows X l := by
    symm
    apply sum_subset (subset_union_right (s₂:=J))
    intro i _ hi
    have he : (X.filter fun v ↦ Close 3 i (l v)) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro v hv
      obtain ⟨hx,hc⟩ := mem_filter.mp hv
      exact hi (mem_biUnion.mpr ⟨v,hx,mem_Icc.mpr hc.symm⟩)
    simp [window,density,pop,he]
  rw [← h]
  exact sum_le_sum_of_subset_of_nonneg subset_union_left (fun i _ _ ↦ window_nonneg X l i)

theorem translate (I : Finset ℤ) (k : ℤ) :
    (∑ j ∈ I, window X l (j+k)) ≤ windows X l := by
  have h := sum_windows X l (I.image (fun j ↦ j+k))
  rw [sum_image (by intro i _ j _ e; exact add_right_cancel e)] at h
  exact h

theorem cover (j : ℤ) :
    density (pop X l 5 j) ≤ window X l (j + -2) + window X l (j + 2) := by
  have hs : (X.filter fun v ↦ Close 5 j (l v)) ⊆
      (X.filter fun v ↦ Close 3 (j + -2) (l v)) ∪ (X.filter fun v ↦ Close 3 (j+2) (l v)) := by
    intro v hv
    obtain ⟨hh,hc⟩ := mem_filter.mp hv
    simp only [mem_union,mem_filter,hh,true_and]
    unfold Close at *
    omega
  refine (density_mono (pop_nonneg ..) ?_).trans (density_subadd (pop_nonneg ..) (pop_nonneg ..))
  unfold pop
  exact_mod_cast (card_le_card hs).trans (card_union_le ..)

variable (m : V → ℝ) (hm : ∀ v, 0 < m v)
    (hmw : ∀ v, m v ≤ √(3+pop X l 2 (l v)))
include hm hmw

theorem one_window (i : ℤ) :
    window X l i ≤ (∑ v ∈ X.filter (fun v ↦ Close 3 i (l v)), 1/m v) +
      (window X l (i + -2) + window X l (i+2))/4 := by
  let T := X.filter (fun v ↦ Close 3 i (l v))
  let x := pop X l 3 i
  let y := pop X l 5 i
  have hx : 0 ≤ x := pop_nonneg ..
  have hxy : x ≤ y := by
    have hs : T ⊆ X.filter (fun v ↦ Close 5 i (l v)) := by
      intro v hv
      obtain ⟨hh,hc⟩ := mem_filter.mp hv
      exact mem_filter.mpr ⟨hh,by unfold Close at *; omega⟩
    unfold x y pop
    exact_mod_cast card_le_card hs
  have hcap (v : V) (hv : v ∈ T) : m v ≤ √(3+y) := by
    have hs : (X.filter fun u ↦ Close 2 (l v) (l u)) ⊆
        X.filter (fun u ↦ Close 5 i (l u)) := by
      intro u hu
      obtain ⟨hh,hc⟩ := mem_filter.mp hu
      exact mem_filter.mpr ⟨hh,(mem_filter.mp hv).2.add hc⟩
    apply (hmw v).trans
    apply Real.sqrt_le_sqrt
    apply add_le_add_right
    unfold y pop
    exact_mod_cast card_le_card hs
  calc
    _ = ∑ _ ∈ T, 1/√(3+x) := by
      rw [sum_const,nsmul_eq_mul,mul_one_div]
      rfl
    _ ≤ ∑ v ∈ T, (1/m v + √(3+y)/(4*(3+x))) := by
      refine sum_le_sum fun v hv ↦ (basic (hm v) hx).trans ?_
      exact add_le_add le_rfl (div_le_div_of_nonneg_right (hcap _ hv) (by positivity))
    _ ≤ _ := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul]
      exact add_le_add le_rfl ((averaged hx hxy).trans
        (div_le_div_of_nonneg_right (cover X l i) (by norm_num)))

theorem overlap : windows X l ≤ 14 * (∑ v ∈ X, 1/m v) := by
  let I := support X l
  have h := sum_le_sum (s:=I) fun i _ ↦ one_window X l m hm hmw i
  rw [sum_add_distrib,← sum_div,sum_add_distrib] at h
  have hsum : (∑ i ∈ I, ∑ v ∈ X.filter (fun v ↦ Close 3 i (l v)), 1/m v) ≤
      7 * (∑ v ∈ X, 1/m v) := by
    simp_rw [sum_filter]
    rw [sum_comm,mul_sum]
    refine sum_le_sum fun v _ ↦ ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right ((band_count l v I 3 (by norm_num)).trans (by norm_num))
      (one_div_nonneg.mpr (hm v).le)
  have he : windows X l = ∑ i ∈ I, window X l i := rfl
  linarith only [h,hsum,he,translate X l I (-2),translate X l I 2]

#print axioms overlap

end
end RadiusGap.Large
