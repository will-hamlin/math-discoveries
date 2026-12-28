import Zykov.CutRows
import Zykov.Singleton

/-! Every cut at the dense endpoint, in the complement. -/

namespace Zykov
open Finset Sum
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {x y : I → ℤ} {s t : ℤ} {S : Finset (I ⊕ I)}

lemma Layout.no_lower (h : Layout x y s t) (nil : ys S = ∅) :
    covered (cap x y) (dense x y s) S := by
  have top : 0 ≤ ∑ i, pay (cap x y) (dense x y s) S (inl i) :=
    sum_nonneg fun i _ => le_trans
      (le_min (need_nn x i) (across_nn h.xp h.yp _ i)) (pay_X _ _ _ _ _)
  have bottom : ∀ j, pay (cap x y) (dense x y s) S (inr j) = across y x (xs S) j := by
    intro j
    have no : inr j ∉ S := by rw [← mem_ys,nil]; simp
    have le : across y x (xs S) j ≤ y j * (s-1) := by
      have big : across y x (xs S) j ≤ across y x univ j := by
        refine sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun k _ _ => ?_)
        split
        · exact le_rfl
        · exact mul_nonneg (h.yp j).le (h.xp k).le
      refine le_trans big ?_
      rw [across,off_diag_sum,h.sx,if_pos (mem_univ _)]
      exact mul_le_mul_of_nonneg_left (by have := h.xp j; omega) (h.yp j).le
    simp [pay,no,dense,into_Y,nil,min_eq_right le]
  have full : (∑ i ∈ xs S, need x i) ≤ ∑ j, across y x (xs S) j := by
    rw [← across_swap]
    refine sum_le_sum fun i _ => ?_
    rw [across,off_diag_sum,h.ty,if_pos (mem_univ _)]
    exact mul_le_mul_of_nonneg_left (by have := h.twice i; have := h.all_cross i i; omega)
      (h.xp i).le
  unfold covered
  rw [split_rows,Fintype.sum_sum_type,nil,sum_empty,add_zero]
  simp only [bottom]
  exact le_trans full (le_add_of_nonneg_left top)

lemma Layout.two_lower (h : Layout x y s t) (many : 2 ≤ (ys S).card) :
    covered (cap x y) (dense x y s) S := by
  have hi : ∀ i, need x i ≤ across x y (ys S) i := by
    intro i
    obtain ⟨j,hj,ne⟩ := exists_mem_ne many i
    exact h.reaches hj ne.symm
  apply h.covers (S := S) rfl (w := 0) (z := 0) (m := mass x)
  · rw [zero_add]
    exact sum_le_sum fun i _ => hi i
  · intro j _
    rw [mul_zero]
    exact across_nn h.yp h.xp _ _
  · exact sum_le_sum fun i _ => le_min le_rfl (hi i)
  · simpa using h.many_cut many rfl

lemma Layout.one_lower (h : Layout x y s t) {j : I} (one : ys S = {j}) :
    covered (cap x y) (dense x y s) S := by
  have jmem : j ∈ ys S := by simp [one]
  have he : ∑ i ∈ ys S, y i = y j := by simp [one]
  have hi : ∀ i, i ≠ j → need x i ≤ across x y (ys S) i :=
    fun i hi => h.reaches jmem hi
  have top : mass x - need x j ≤ ∑ i, min (need x i) (across x y (ys S) i) := by
    unfold mass
    rw [← sum_erase_eq_sub (mem_univ j)]
    have nn : ∀ i, 0 ≤ min (need x i) (across x y (ys S) i) :=
      fun i => le_min (need_nn x i) (across_nn h.xp h.yp _ i)
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := fun i =>
      min (need x i) (across x y (ys S) i)) (subset_univ (univ.erase j)) (fun i _ _ => nn i))
    exact sum_le_sum fun i hm => le_min le_rfl (hi i (mem_erase.mp hm).1)
  by_cases both : j ∈ xs S
  · apply h.covers he (w := need x j) (z := x j) _ _ top
    · have b := h.doubleton j
      simpa [internal,one] using b
    · rw [← sum_erase_add (xs S) (need x) both, add_comm]
      have le := sum_le_sum_of_subset_of_nonneg (f := across x y (ys S))
        (erase_subset j (xs S)) (fun i _ _ => across_nn h.xp h.yp (ys S) i)
      exact add_le_add_right (le_trans (sum_le_sum fun i hm => hi i (mem_erase.mp hm).1) le) _
    · intro i hn
      exact across_one h.yp h.xp both (by rintro rfl; exact hn jmem)
  · apply h.covers he (w := 0) (z := 0) _ _ top
    · simpa [internal,one] using h.singleton j
    · rw [zero_add]
      exact sum_le_sum fun i hm => hi i (by rintro rfl; exact both hm)
    · intro i _
      rw [mul_zero]
      exact across_nn h.yp h.xp _ i

/-- The residual capacity graph admits the dense degree t. -/
theorem dense_endpoint (h : Layout x y s t) : cuts (cap x y) (want x y t) (want x y t) := by
  apply dense_complement h.sx h.ty
  apply cuts_of_covered (host_nn h.xp h.yp) (host_sym x y)
  intro S
  by_cases nil : (ys S).card = 0
  · exact h.no_lower (card_eq_zero.mp nil)
  by_cases one : (ys S).card = 1
  · obtain ⟨j,hj⟩ := card_eq_one.mp one
    exact h.one_lower hj
  exact h.two_lower (by omega)

end Zykov
