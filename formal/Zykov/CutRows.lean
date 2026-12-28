import Zykov.Many

/-! Split a dense cut into its two rows. The cross-terms appear on both
sides and cancel, up to the exceptional singleton column. -/

namespace Zykov
open Finset Sum
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {x y : I → ℤ} {s t q : ℤ} {S : Finset (I ⊕ I)}

def across (x y : I → ℤ) (J : Finset I) (i : I) :=
  ∑ j ∈ J, if i = j then 0 else x i * y j

omit [Fintype I] in
lemma across_swap (x y : I → ℤ) (P J : Finset I) :
    (∑ i ∈ P, across x y J i) = ∑ j ∈ J, across y x P j := by
  unfold across
  rw [sum_comm]
  simp [eq_comm,mul_comm]

omit [Fintype I] in
lemma across_nn (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (J : Finset I) (i : I) :
    0 ≤ across x y J i := by
  refine sum_nonneg fun j _ => ?_
  split
  · exact le_rfl
  · exact mul_nonneg (hx i).le (hy j).le

omit [Fintype I] in
lemma across_one (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) {J : Finset I} {i j : I}
    (hj : j ∈ J) (ne : i ≠ j) : x i * y j ≤ across x y J i := by
  let f := fun j => if i = j then 0 else x i * y j
  have h : f j ≤ ∑ k ∈ J, f k := by
    refine single_le_sum (fun k _ => ?_) hj
    unfold f
    split
    · exact le_rfl
    · exact mul_nonneg (hx i).le (hy k).le
  simpa only [f,if_neg ne,across] using h

lemma Layout.reaches (h : Layout x y s t) {J : Finset I} {i j : I}
    (hj : j ∈ J) (ne : i ≠ j) : need x i ≤ across x y J i :=
  le_trans (mul_le_mul_of_nonneg_left (h.all_cross i j) (h.xp i).le)
    (across_one h.xp h.yp hj ne)

lemma into_X (x y : I → ℤ) (S : Finset (I ⊕ I)) (i : I) :
    into (cap x y) S (inl i) = across x y (ys S) i := by
  rw [into,split_rows]
  simp [cap,across]

lemma into_Y (x y : I → ℤ) (S : Finset (I ⊕ I)) (j : I) :
    into (cap x y) S (inr j) = across y x (xs S) j +
      y j * ((∑ k ∈ ys S, y k) - if j ∈ ys S then y j else 0) := by
  rw [into,split_rows]
  simp only [cap,across,off_diag_sum]

lemma pay_X (x y : I → ℤ) (s : ℤ) (S : Finset (I ⊕ I)) (i : I) :
    min (need x i) (across x y (ys S) i) ≤ pay (cap x y) (dense x y s) S (inl i) := by
  unfold pay
  rw [into_X]
  split
  · exact min_le_right _ _
  · exact le_rfl

lemma Layout.pay_Y (h : Layout x y s t) (he : ∑ i ∈ ys S, y i = q)
    {z : ℤ} (outside : ∀ j, j ∉ ys S → y j * z ≤ across y x (xs S) j) :
    (∑ i ∈ xs S, across x y (ys S) i) + internal y (ys S) q +
        (t-q) * min (s-1) (q+z) ≤ ∑ j, pay (cap x y) (dense x y s) S (inr j) := by
  rw [across_swap, ← sum_add_sum_compl (ys S) (fun j => pay (cap x y) (dense x y s) S (inr j))]
  apply add_le_add
  · unfold internal
    rw [← sum_add_distrib]
    refine sum_le_sum fun j hj => ?_
    simp only [pay,mem_ys.mp hj,if_true,into_Y,he,hj,le_refl]
  · have eq : t-q = ∑ j ∈ (ys S)ᶜ, y j := by
      have := sum_add_sum_compl (ys S) y
      rw [h.ty,he] at this
      omega
    rw [eq,Finset.sum_mul]
    refine sum_le_sum fun j hj => ?_
    have hn := mem_compl.mp hj
    have hn' : inr j ∉ S := fun e => hn (mem_ys.mpr e)
    simp only [pay,hn',if_false,into_Y,he,hn,sub_zero,dense,Sum.elim_inr]
    refine le_min (mul_le_mul_of_nonneg_left (min_le_left _ _) (h.yp j).le)
      (le_trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (h.yp j).le) ?_)
    rw [mul_add,add_comm]
    exact add_le_add_left (outside j hn) _

/-- For a given cut, pay the upper cells from selected lower cells, except
for a possible deficit w. Every unselected lower cell also sees at least
z selected vertices in the upper row. -/
lemma Layout.covers (h : Layout x y s t) (he : ∑ i ∈ ys S, y i = q)
    {w z m : ℤ} (loss : (∑ i ∈ xs S, need x i) ≤ w + ∑ i ∈ xs S, across x y (ys S) i)
    (outside : ∀ j, j ∉ ys S → y j * z ≤ across y x (xs S) j)
    (top : m ≤ ∑ i, min (need x i) (across x y (ys S) i))
    (main : q * (s-1) + w ≤ m + internal y (ys S) q + (t-q) * min (s-1) (q+z)) :
    covered (cap x y) (dense x y s) S := by
  have bott := h.pay_Y he outside
  have fir := top.trans (sum_le_sum (s := univ) fun i _ => pay_X x y s S i)
  unfold covered
  rw [split_rows,Fintype.sum_sum_type]
  change (∑ i ∈ xs S, need x i) + (∑ i ∈ ys S, y i * (s-1)) ≤ _
  rw [← Finset.sum_mul,he]
  omega

end Zykov
