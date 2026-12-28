import Zykov.Layout

/-! Estimates for the balanced cell sizes at the dense endpoint. -/

namespace Zykov
open Finset
variable {I : Type*} [Fintype I]

def need (x : I → ℤ) (i : I) := x i * (x i - 1)

def mass (x : I → ℤ) := ∑ i, need x i

private lemma consec (a : ℤ) : 0 ≤ a * (a-1) := by
  rcases le_or_gt a 0 with h|h
  · exact mul_nonneg_of_nonpos_of_nonpos h (by omega)
  · exact mul_nonneg h.le (by omega)

omit [Fintype I] in
lemma need_nn (x : I → ℤ) (i : I) : 0 ≤ need x i := consec _

lemma mass_nn (x : I → ℤ) : 0 ≤ mass x := sum_nonneg fun i _ => need_nn x i

lemma least_cell {x : I → ℤ} (bx : balanced x) (pos : ∀ i, 0 < x i) (ne : Nonempty I) :
    ∃ u : ℤ, 1 ≤ u ∧ (∀ i, u ≤ x i ∧ x i ≤ u+1) ∧ ∃ i, x i = u := by
  obtain ⟨i,_,hi⟩ := exists_min_image univ x univ_nonempty
  exact ⟨x i,by have := pos i; omega,fun j => ⟨hi j (mem_univ j),bx j i⟩,i,rfl⟩

lemma sum_base {x : I → ℤ} {s u : ℤ} (hs : ∑ i, x i = s)
    (h : ∀ i, u ≤ x i) : (Fintype.card I : ℤ) * u ≤ s := by
  have e : (∑ _ : I, u) ≤ ∑ i, x i := sum_le_sum fun i _ => h i
  simpa [hs] using e

lemma sum_top {x : I → ℤ} {s u : ℤ} (hs : ∑ i, x i = s)
    (h : ∀ i, x i ≤ u) : s ≤ (Fintype.card I : ℤ) * u := by
  have e : (∑ i, x i) ≤ ∑ _ : I, u := sum_le_sum fun i _ => h i
  simpa [hs] using e

omit [Fintype I] in
lemma two_more {s : Finset I} (g : I → ℤ) {m : ℤ}
    (hm : 0 ≤ m) (cnt : 2 ≤ s.card) (low : ∀ i ∈ s, m ≤ g i) :
    2*m ≤ ∑ i ∈ s, g i := by
  have h : (∑ _ ∈ s, m) ≤ ∑ i ∈ s, g i := sum_le_sum low
  simp only [sum_const,nsmul_eq_mul] at h
  exact le_trans (mul_le_mul_of_nonneg_right (by omega) hm) h

variable {x y : I → ℤ} {s t : ℤ}

lemma Layout.twice (h : Layout x y s t) (i : I) : 2*y i ≤ t := by
  classical
  have a := h.many
  have b := h.yp i
  have c : 2 ≤ (univ.erase i).card := by simp; omega
  have lo : ∀ j, y i - 1 ≤ y j := fun j => by have := h.by' i j; omega
  have e := two_more y (m := y i-1) (by omega) c (fun j _ => lo j)
  rw [sum_erase_eq_sub (mem_univ i),h.ty] at e
  have := h.lo
  have := h.le
  omega

lemma Layout.small_cell (h : Layout x y s t) (i : I) (eq : t = 2*y i) :
    x i = 1 := by
  classical
  have a := h.many
  have c : 2 ≤ (univ.erase i).card := by simp; omega
  have d := two_more y (m := y i - 1) (by have := h.yp i; omega) c
    (fun j _ => by have := h.by' i j; omega)
  rw [sum_erase_eq_sub (mem_univ i),h.ty] at d
  have le := h.le
  have xi := h.xp i
  have yi := h.yp i
  have lo : ∀ j, x i + y i - 1 ≤ x j + y j := by
    intro j
    have := h.bz i j
    dsimp only at this
    omega
  have e := two_more (fun j => x j + y j) (m := x i + y i - 1)
    (by omega) c (fun j _ => lo j)
  rw [sum_erase_eq_sub (mem_univ i), sum_add_distrib,h.sx,h.ty] at e
  have := h.lo
  omega

/-- The slope at a balanced integer row with entries m and m+1 controls
the pair count at every other integer row. -/
lemma Layout.mass_le (h : Layout x y s t) :
    ∑ i, y i * (s-1-t+y i) ≤ mass x := by
  obtain ⟨m,hm,span,_⟩ := least_cell h.by' h.yp h.nonempty
  have l := sum_base h.ty (fun i => (span i).1)
  have ht : 2*m ≤ t := le_trans
    (mul_le_mul_of_nonneg_right (by have := h.many; omega) (by omega)) l
  have e : ∀ i, y i * (s-1-t+y i) ≤ need x i + 2*m*(y i - x i) - (t-s)*y i := by
    intro i
    have lo := consec (x i - m)
    have : y i = m ∨ y i = m+1 := by have := span i; omega
    unfold need
    rcases this with g|g <;> rw [g] <;> linarith only [lo]
  have z := sum_le_sum (s := univ) fun i _ => e i
  simp only [sum_sub_distrib,sum_add_distrib,← Finset.mul_sum,h.sx,h.ty] at z
  unfold mass
  linarith only [z,mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr h.le)]

lemma Layout.partial_mass (h : Layout x y s t) (J : Finset I) :
    ∑ i ∈ J, y i * (s-1-t+y i) ≤ mass x := by
  by_cases hp : ∃ j, 0 < s-1-t+y j
  · obtain ⟨j,hj⟩ := hp
    refine le_trans ?_ h.mass_le
    exact sum_le_sum_of_subset_of_nonneg (subset_univ J) fun i _ _ =>
      mul_nonneg (h.yp i).le (by have := h.by' j i; omega)
  · refine le_trans ?_ (mass_nn x)
    exact sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (h.yp i).le
      (le_of_not_gt fun e => hp ⟨i,e⟩)

lemma Layout.mass_lower (h : Layout x y s t) : 2*(s-(Fintype.card I : ℤ)) ≤ mass x := by
  have e : ∀ i, 2*(x i-1) ≤ need x i := by
    intro i
    unfold need
    linarith only [consec (x i-1)]
  have z := sum_le_sum (s := univ) fun i _ => e i
  simpa [mass,← Finset.mul_sum,sum_sub_distrib,h.sx] using z

end Zykov
