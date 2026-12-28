import Cazenave.RemovalGraph

/-! Equality on stars and strictness at order two. -/
namespace RandicGap.Removal
open SimpleGraph Matrix Finset Real DiameterGap DiameterQuestion RankQuestion
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
  [DecidableRel G.Adj] [Nontrivial V]

theorem complete_second (h : ∀ u v, G.Adj u v ↔ u ≠ v) : second G ≤ -1 := by
  let L : (V → ℝ) →ₗ[ℝ] ℝ := ∑ v, LinearMap.proj v
  apply upper_second G L
  intro x hx
  have hz : ∑ v, x v = 0 := by simpa [L,LinearMap.sum_apply] using hx
  rw [form,mul_sum]
  refine le_of_eq (sum_congr rfl fun v _ ↦ ?_)
  have hn : nbr G univ v = univ.erase v := by
    ext w
    simp [mem_nbr,h v w,ne_comm]
  rw [row,hn,sum_erase_eq_sub (mem_univ v),hz]
  ring

theorem star_index (h : RankQuestion.star G) : (index G)^2 = (Fintype.card V:ℝ)-1 := by
  obtain ⟨z,hz⟩ := h
  let S := (univ : Finset V).erase z
  let f := weight G univ
  have hc : S.card = Fintype.card V - 1 := by simp [S]
  have hp : 0 < (S.card:ℝ) := by
    have ht : 1 < Fintype.card V := Fintype.one_lt_card
    exact_mod_cast (show 0 < S.card by omega)
  have hn : nbr G univ z = S := by ext v; simp [S,mem_nbr,hz,ne_comm]
  have hv (v : V) (h : v ∈ S) : nbr G univ v = {z} := by
    have hne := (mem_erase.mp h).1
    ext w
    simp only [mem_nbr,mem_univ,true_and,hz,hne,false_or,mem_singleton]
    exact ⟨And.right,fun he ↦ ⟨he.symm ▸ hne,he⟩⟩
  have h1 : ∀ v ∈ S, f v = 1 := by
    intro v h
    simp [f,weight,deg,hv v h]
  have h2 : row G univ f z = S.card := by
    rw [row,hn,sum_congr rfl h1]
    simp
  have h3 : ∑ v ∈ S, f v * row G univ f v = (S.card:ℝ) * f z := by
    rw [← nsmul_eq_mul,← sum_const]
    refine sum_congr rfl fun v h ↦ ?_
    rw [h1 v h,row,hv v h,sum_singleton,one_mul]
  have ht : form G univ f f = 2*((S.card:ℝ)*f z) := by
    rw [form,← sum_erase_add _ _ (mem_univ z),h3,h2]
    ring
  rw [index_eq_randic,randic,ht,show f z = 1/√(S.card:ℝ) by simp only [f,weight,deg,hn]]
  have hw : (Fintype.card V:ℝ) - 1 = S.card := by
    rw [hc,Nat.cast_sub Fintype.card_pos,Nat.cast_one]
  rw [hw,show 2*((S.card:ℝ)*(1/√(S.card:ℝ)))/2 = √(S.card:ℝ) by
    have ha := Real.sqrt_pos.mpr hp
    field_simp
    nlinarith only [Real.sq_sqrt hp.le],Real.sq_sqrt hp.le]

theorem star_second (hs : 3 ≤ Fintype.card V) (h : RankQuestion.star G) : second G = 0 := by
  obtain ⟨z,hz⟩ := h
  apply le_antisymm
  · apply upper_second G (LinearMap.proj z)
    intro x hx
    change x z = 0 at hx
    rw [zero_mul,form]
    apply le_of_eq
    apply sum_eq_zero
    intro v _
    by_cases hv : v=z
    · rw [hv,hx,zero_mul]
    · have hr : row G univ x v = 0 := by
        exact sum_eq_zero fun w hw ↦ ((hz v w).mp (mem_nbr.mp hw).2).2.resolve_left hv ▸ hx
      rw [hr,mul_zero]
  · apply singular_nonneg
    have hcard : 1 < ((univ:Finset V).erase z).card := by simp; omega
    obtain ⟨u,hu,v,hv,huv⟩ := Finset.one_lt_card.mp hcard
    apply Matrix.det_zero_of_row_eq huv
    funext w
    have hleaf (a : V) (ha : a ∈ (univ:Finset V).erase z) : G.Adj a w ↔ w=z := by
      rw [hz]
      have haz := (mem_erase.mp ha).1
      exact ⟨fun e ↦ e.2.resolve_left haz,fun he ↦ ⟨he.symm ▸ haz,Or.inr he⟩⟩
    simp only [SimpleGraph.adjMatrix_apply,hleaf u hu,hleaf v hv]

theorem star_answer (h : RankQuestion.star G) : RankQuestion.Statement G := by
  intro hc
  rw [rank_form G hc,star_index G h]
  by_cases hs : 3 ≤ Fintype.card V
  · rw [star_second G hs h,add_zero]
    exact ⟨le_rfl,iff_of_true rfl ⟨hs,h⟩⟩
  obtain ⟨z,hz⟩ := h
  have ha (u v : V) : G.Adj u v ↔ u ≠ v := by
    refine ⟨fun he ↦ he.ne,fun he ↦ (hz u v).mpr ⟨he,?_⟩⟩
    by_contra! hne
    have h2 : 1 < ((univ:Finset V).erase z).card := Finset.one_lt_card.mpr
      ⟨u,mem_erase.mpr ⟨hne.1,mem_univ _⟩,v,mem_erase.mpr ⟨hne.2,mem_univ _⟩,he⟩
    simp at h2
    omega
  have ht := complete_second G ha
  exact ⟨by linarith, iff_of_false (by linarith) (fun hbad ↦ hs hbad.1)⟩

theorem large_answer (hs : 7 ≤ Fintype.card V) : RankQuestion.Statement G := by
  by_cases h : RankQuestion.star G
  · exact star_answer G h
  intro hc
  have hn := large_nonstar G hc h hs
  exact ⟨hn.le,iff_of_false hn.ne (fun hbad ↦ h hbad.2)⟩

#print axioms star_answer
#print axioms large_answer
end
end RandicGap.Removal
