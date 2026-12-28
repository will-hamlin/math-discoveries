import Zykov.Cuts

/-! Weighted Hall inequalities suffice if every allowed edge can carry the
smaller of the two demands. Only independent sets have to be tested. -/

namespace Zykov
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {C : Mat V} {b : V → ℤ}

def nbr (C : Mat V) (S : Finset V) := univ.filter fun j => ∃ i ∈ S, 0 < C i j

omit [DecidableEq V] in
@[simp] lemma mem_nbr {S : Finset V} {j : V} :
    j ∈ nbr C S ↔ ∃ i ∈ S, 0 < C i j := by simp [nbr]

omit [DecidableEq V] in
lemma nbr_mono {S T : Finset V} (h : S ⊆ T) : nbr C S ⊆ nbr C T := by
  intro i hi
  obtain ⟨j,hj,hc⟩ := mem_nbr.mp hi
  exact mem_nbr.mpr ⟨j,h hj,hc⟩

lemma hall_of_independent (cs : sym C) (bn : ∀ i, 0 ≤ b i)
    (h : ∀ S : Finset V, Disjoint S (nbr C S) → ∑ i ∈ S, b i ≤ ∑ j ∈ nbr C S, b j)
    (S : Finset V) : ∑ i ∈ S, b i ≤ ∑ j ∈ nbr C S, b j := by
  let R := S \ nbr C S
  have sub : R ⊆ S := sdiff_subset
  have dj : Disjoint S (nbr C R) := by
    refine disjoint_left.mpr fun i hi hi' => ?_
    obtain ⟨j,hj,hc⟩ := mem_nbr.mp hi'
    apply (mem_sdiff.mp hj).2
    exact mem_nbr.mpr ⟨i,hi,by rw [cs]; exact hc⟩
  have t := h R (Disjoint.mono_left sub dj)
  have inc : (S \ R) ∪ nbr C R ⊆ nbr C S := by
    refine union_subset ?_ (nbr_mono sub)
    intro i hi
    simp [R] at hi
    exact mem_nbr.mpr hi.2
  have le := sum_le_sum_of_subset_of_nonneg (f := b) inc (fun i _ _ => bn i)
  rw [sum_union (Disjoint.mono_left sdiff_subset dj)] at le
  have := sum_sdiff (f := b) sub
  omega

/-- Rows whose out-capacity is insufficient can charge each neighbor outside
the sink set its full demand. All other rows pay their own demand. -/
theorem cuts_of_hall (cn : nonnegative C) (cs : sym C) (bn : ∀ i, 0 ≤ b i)
    (big : ∀ i j, 0 < C i j → min (b i) (b j) ≤ C i j)
    (hh : ∀ S : Finset V, Disjoint S (nbr C S) → ∑ i ∈ S, b i ≤ ∑ j ∈ nbr C S, b j) :
    cuts C b b := by
  intro S T
  let R := S.filter fun i => into C Tᶜ i < b i
  have sub : R ⊆ S := filter_subset _ _
  have h : (∑ i ∈ S \ R, b i) ≤ box C (S \ R) Tᶜ := by
    refine sum_le_sum fun i hi => ?_
    change b i ≤ into C Tᶜ i
    exact le_of_not_gt fun h' => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,h'⟩)
  have aux : (∑ j ∈ nbr C R, b j) ≤ (∑ j ∈ T, b j) + box C R Tᶜ := by
    rw [box_flip cs, ← sum_inter_add_sum_sdiff (nbr C R) T b]
    apply add_le_add
    · exact sum_le_sum_of_subset_of_nonneg inter_subset_right (fun i _ _ => bn i)
    · have inc : nbr C R \ T ⊆ Tᶜ := fun j hj => mem_compl.mpr (mem_sdiff.mp hj).2
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
        (f := fun j => into C R j) inc (fun j _ _ => sum_nonneg fun i _ => cn j i))
      refine sum_le_sum fun j hj => ?_
      obtain ⟨i,hi,he⟩ := mem_nbr.mp (mem_sdiff.mp hj).1
      have bound := big i j he
      have cap : C i j ≤ into C Tᶜ i := single_le_sum (fun k _ => cn i k) (inc hj)
      have lt : into C Tᶜ i < b i := (mem_filter.mp hi).2
      have rev : C j i ≤ into C R j := single_le_sum (fun k _ => cn j k) hi
      rw [cs j i] at rev
      omega
  have u := hall_of_independent cs bn hh R
  have v := sum_sdiff (f := b) sub
  have w : box C (S \ R) Tᶜ + box C R Tᶜ = box C S Tᶜ := sum_sdiff sub
  omega

end Zykov
