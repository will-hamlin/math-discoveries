import Cazenave.SmallLocal

/-! Pay each end of an outside edge. The two charges are covered jointly. -/
namespace RadiusGap
open SimpleGraph Finset Real DiameterGap RandicGap Grid
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {P : Finset V} {l : V → ℤ}
  {a b v i : V} {D : ℕ} {p : Price}

theorem Degrees.reserve_inside (hd : Degrees G D) (X : Finset V) :
    (∑ v ∈ X, deg G X v * reserve G D v) ≤
      √D * ∑ v ∈ X, weight G univ v * row G X (weight G univ) v := by
  have ht (v : V) : 1 ≤ √D * weight G univ v := by
    rw [weight,← mul_div_assoc,mul_one]
    exact (one_le_div (Real.sqrt_pos.mpr (by linarith only [hd.low v]))).mpr
      (Real.sqrt_le_sqrt (hd.high v))
  have hedge (v u : V) : reserve G D v + reserve G D u ≤
      2*√D * (weight G univ v * weight G univ u) := by
    have h : 0 < √(D:ℝ) :=
      Real.sqrt_pos.mpr (by linarith only [hd.low v,hd.high v])
    apply le_of_mul_le_mul_left _ h
    unfold reserve
    simp only [mul_add,mul_sub,mul_div_cancel₀ _ h.ne']
    linarith only [mul_nonneg (sub_nonneg.mpr (ht v)) (sub_nonneg.mpr (ht u))]
  let one : V → ℝ := fun _ ↦ 1
  have hr (v : V) : row G X one v = deg G X v := by simp [one,row,deg]
  have hs : form G X (reserve G D) one + form G X one (reserve G D) ≤
      2*√D * ∑ v ∈ X, weight G univ v * row G X (weight G univ) v := by
    rw [form,form,← sum_add_distrib,mul_sum]
    refine sum_le_sum fun v _ ↦ ?_
    simp only [row,one,one_mul,mul_sum,mul_one,← sum_add_distrib]
    exact sum_le_sum fun u _ ↦ hedge v u
  rw [form_symm _ _ one,form] at hs
  simp_rw [hr,mul_comm (reserve G D _)] at hs
  linarith only [hs]

theorem Degrees.reserve_total (hd : Degrees G D) (v : V) :
    deg G univ v * reserve G D v = 2*√(deg G univ v) - deg G univ v/√D := by
  have hv : 0 < deg G univ v := by linarith only [hd.low v]
  have he : deg G univ v * weight G univ v = √(deg G univ v) := by
    unfold weight
    rw [← mul_div_assoc,mul_one,div_eq_iff (by positivity),← pow_two,Real.sq_sqrt hv.le]
  unfold reserve
  rw [mul_sub,mul_one_div]
  linarith only [he]

def surplus (G : SimpleGraph V) (P : Finset V) (a b : V) (p : Price) (v : V) : ℝ :=
  (min 2 (count G v):ℕ)*(unit (p.sigma (count G v)):ℝ) -
    ∑ i ∈ nbr G P v, extraAt G P a b p v i

namespace Frame
variable (f : Frame G P l a b)
include f

theorem surplus_nonneg (p : Price) (v : V) : 0 ≤ surplus G P a b p v := by
  obtain ⟨_,path⟩ := f.path
  let T := (nbr G P v).filter (fun i ↦ i ∈ special G P a b)
  have h₁ : T ⊆ special G P a b := fun _ hi ↦ (mem_filter.mp hi).2
  have h₂ : T ⊆ nbr G univ v :=
    fun _ hi ↦ mem_nbr.mpr ⟨mem_univ _,(mem_nbr.mp (mem_filter.mp hi).1).2⟩
  have h : T.card ≤ min 2 (count G v) :=
    le_min ((card_le_card h₁).trans path.special_card.le) (card_le_card h₂)
  unfold surplus extraAt
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast h) (unit_nonneg _))

theorem surplus_sum (hd : Degrees G D) (hp : Valid p D) :
    (unit p.addon:ℝ) ≤ ∑ v ∈ rest P, surplus G P a b p v := by
  obtain ⟨v,hv,hno⟩ := f.remote
  obtain ⟨_,path⟩ := f.path
  have hrest : v ∈ rest P := mem_sdiff.mpr ⟨mem_univ _,hv⟩
  have he : (∑ i ∈ nbr G P v, extraAt G P a b p v i) = 0 := by
    refine sum_eq_zero fun i hi ↦ ?_
    have he₁ := path.ends_near
    have he₂ : ¬ G.Adj b a := fun e ↦ he₁ e.symm
    rcases hno i hi with rfl|rfl <;> simp [extraAt,special,he₁,he₂]
  apply le_trans _ (single_le_sum (fun x _ ↦ f.surplus_nonneg p x) hrest)
  rw [surplus,he,sub_zero]
  apply le_trans (hp.supplement (count G v))
  have n : 1 ≤ min 2 (count G v) := le_min (by decide) (hd.positive v)
  exact le_mul_of_one_le_left (unit_nonneg _) (by exact_mod_cast n)

end Frame
end
end RadiusGap
