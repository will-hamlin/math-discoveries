import Zykov.Spread

/-! Dense cuts with just one second-row cell. -/

namespace Zykov
open Finset
variable {I : Type*} [Fintype I] {x y : I → ℤ} {s t : ℤ}

private lemma quadratic {u v r : ℤ} (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hr : 1 ≤ r) (more : u+2 ≤ v → 2*(v-u-1) ≤ r) :
    v*(v-1-r) ≤ 2*u*(u-1) := by
  by_cases h : v ≤ u+1
  · calc
      _ ≤ v*(u-1) := mul_le_mul_of_nonneg_left (by omega) (by omega)
      _ ≤ (2*u)*(u-1) := mul_le_mul_of_nonneg_right (by omega) (by omega)
  · specialize more (by omega)
    have aux : 0 ≤ (u-1)*(u-2) := by
      by_cases e : u = 1
      · simp [e]
      · exact mul_nonneg (by omega) (by omega)
    have prod : 2 ≤ (v-u)*(v-u-1) := by
      exact le_trans (show (2 : ℤ) ≤ 2*1 by omega)
        (mul_le_mul (by omega) (by omega) (by omega) (by omega))
    have lo := mul_le_mul_of_nonneg_left more (show 0 ≤ v by omega)
    linarith only [aux,prod,lo]

lemma Layout.remaining (h : Layout x y s t) {u : ℤ} (hu : 1 ≤ u)
    (lower : ∀ j, u ≤ x j) (i : I) : 2*(u*(u-1)) ≤ mass x - need x i := by
  classical
  unfold mass
  rw [← sum_erase_eq_sub (mem_univ i)]
  refine two_more _ (mul_nonneg (by omega) (by omega)) (by simp; have := h.many; omega) ?_
  intro j _
  have := lower j
  exact mul_le_mul this (by omega) (by omega) (by omega)

/-- When the rows have equal size every lower cell has at least one upper
cell of at least its size in a different column. -/
lemma Layout.partner (h : Layout x y s t) (eq : s = t) (i : I) :
    ∃ j, j ≠ i ∧ y i ≤ x j := by
  classical
  by_contra bad
  have lt : ∀ j, j ≠ i → x j < y i := fun j ne =>
    lt_of_not_ge (fun hh => bad ⟨j,ne,hh⟩)
  obtain ⟨j,_,ne⟩ := exists_mem_ne (s := univ) (by rw [card_univ]; have := h.many; omega) i
  have l := lt j ne
  have le : ∀ k, x k ≤ y k := by
    intro k
    by_cases hk : k = i
    · subst k
      have := h.bx i j
      omega
    · have := lt k hk
      have := h.by' i k
      omega
  have he : ∀ k, x k = y k := by
    intro k
    by_contra hc
    have e := sum_lt_sum (s := univ) (fun k _ => le k)
      ⟨k,mem_univ k,lt_of_le_of_ne (le k) hc⟩
    rw [h.sx,h.ty,eq] at e
    omega
  have := h.bz i j
  dsimp only at this
  rw [he,he] at this
  rw [he] at l
  omega

private lemma Layout.singleton_gap (h : Layout x y s t) (i : I) :
    y i * (y i - 1 - (t-s)) ≤ mass x - need x i := by
  classical
  obtain ⟨u,hu,b,⟨k,hk⟩⟩ := least_cell h.bx h.xp h.nonempty
  by_cases e : s = t
  · obtain ⟨j,ne,hj⟩ := h.partner e i
    have z : need x j ≤ mass x - need x i := by
      unfold mass
      rw [← sum_erase_eq_sub (mem_univ i)]
      exact single_le_sum (fun a _ => need_nn x a) (mem_erase.mpr ⟨ne,mem_univ j⟩)
    rw [e,sub_self,sub_zero]
    have := h.yp i
    exact le_trans (mul_le_mul hj (sub_le_sub_right hj _) (by omega) (h.xp j).le) z
  · have := h.le
    refine le_trans (quadratic hu (by have := h.yp i; omega) (by omega) ?_)
      (by simpa [mul_assoc] using h.remaining hu (fun i => (b i).1) i)
    intro high
    have strict₁ : s < (Fintype.card I : ℤ)*(u+1) := by
      have he : (∑ j, x j) < ∑ _ : I, (u+1) :=
        sum_lt_sum (fun j _ => (b j).2) ⟨k,mem_univ k,by omega⟩
      simpa [h.sx] using he
    have strict₂ : (Fintype.card I : ℤ)*(y i-1) < t := by
      have he : (∑ _ : I, (y i-1)) < ∑ j, y j :=
        sum_lt_sum (f := fun _ => y i-1) (g := y) (fun j _ => by have := h.by' i j; omega) ⟨i,mem_univ i,by omega⟩
      simpa [h.ty,mul_sub] using he
    have mul : 2*(y i-u-2) ≤ (Fintype.card I : ℤ)*(y i-u-2) :=
      mul_le_mul_of_nonneg_right (by have := h.many; omega) (by omega)
    linarith only [strict₁,strict₂,mul]

lemma Layout.singleton (h : Layout x y s t) (i : I) :
    y i * (s-1) ≤ mass x - need x i + (t-y i) * min (s-1) (y i) := by
  rcases le_total (y i) (s-1) with l|l
  · rw [min_eq_right l]
    linarith only [h.singleton_gap i]
  · rw [min_eq_left l]
    have := h.many
    have := h.lo
    have := h.twice i
    have m := mul_le_mul_of_nonneg_right (show y i ≤ t-y i by omega) (show 0 ≤ s-1 by omega)
    have e : need x i ≤ mass x := single_le_sum (fun j _ => need_nn x j) (mem_univ i)
    omega

lemma Layout.doubleton (h : Layout x y s t) (i : I) :
    y i * (s-1) + need x i ≤ mass x - need x i + (t-y i) * min (s-1) (y i+x i) := by
  have t2 := h.twice i
  have xp := h.xp i
  have r : 2 ≤ s-1 := by have := h.lo; have := h.many; omega
  rcases le_total (y i+x i) (s-1) with l|l
  · have cut := h.singleton i
    rw [min_eq_right (by omega : y i ≤ s-1)] at cut
    rw [min_eq_right l]
    have z : need x i ≤ (t-y i) * x i := by
      unfold need
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (by have := h.all_cross i i; omega) xp.le
    rw [mul_add]
    omega
  · rw [min_eq_left l]
    by_cases e : t = 2*y i
    · have z : need x i = 0 := by simp [need,h.small_cell i e]
      rw [z]
      linarith only [mass_nn x,congrArg (fun a => a * (s-1)) e]
    · obtain ⟨u,hu,b,_⟩ := least_cell h.bx h.xp h.nonempty
      have rem := h.remaining hu (fun i => (b i).1) i
      have up : need x i ≤ (u+1)*u :=
        mul_le_mul (b i).2 (by have := b i; omega) (by omega) (by omega)
      have aux : (u+1)*u - 2*(u*(u-1)) ≤ 2 := by
        by_cases g : u = 1
        · subst u; decide
        have z : 0 ≤ (u-1)*(u-2) := mul_nonneg (by omega) (by omega)
        linarith only [z]
      have z : (s-1) ≤ (t-2*y i)*(s-1) :=
        le_mul_of_one_le_left (by omega) (by omega)
      linarith only [rem,up,aux,z,r]

end Zykov
