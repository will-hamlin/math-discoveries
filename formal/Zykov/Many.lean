import Zykov.Spread

/-! Dense cuts meeting at least two cells in the second row. -/

namespace Zykov
open Finset
variable {I : Type*} [Fintype I] {x y : I → ℤ} {s t q : ℤ}

def internal (y : I → ℤ) (J : Finset I) (q : ℤ) := ∑ i ∈ J, y i * (q - y i)

omit [Fintype I] in
lemma internal_nn {J : Finset I} (hy : ∀ i, 0 < y i) (e : ∑ i ∈ J, y i = q) :
    0 ≤ internal y J q := by
  refine sum_nonneg fun i hi => mul_nonneg (hy i).le (sub_nonneg.mpr ?_)
  rw [← e]
  exact single_le_sum (fun j _ => (hy j).le) hi

omit [Fintype I] in
private lemma slack_sum {J : Finset I} (e : ∑ i ∈ J, y i = q) (p : ℤ) :
    internal y J q = q * (q-p) + ∑ i ∈ J, y i * (p-y i) := by
  calc
    _ = ∑ i ∈ J, (y i * (q-p) + y i * (p-y i)) := by
      refine sum_congr rfl fun i _ => ?_
      ring
    _ = _ := by rw [sum_add_distrib,← Finset.sum_mul,e]

private lemma full_cut (h : Layout x y s t) {J : Finset I} (e : ∑ i ∈ J, y i = q) :
    q * (s-1) ≤ mass x + internal y J q + (t-q)*q := by
  have he : (∑ i ∈ J, y i * (s-1-t+y i)) + internal y J q = q * (s-1-t+q) := by
    unfold internal
    rw [← sum_add_distrib]
    conv => rhs; lhs; rw [← e]
    rw [Finset.sum_mul]
    refine sum_congr rfl fun i _ => ?_
    ring
  linarith only [he,h.partial_mass J]

private lemma omitted_large (h : Layout x y s t) {J : Finset I} (e : ∑ i ∈ J, y i = q)
    (hi : s-1 < q) (p : ℤ)
    (bd : ∀ i ∈ J, y i ≤ p) :
    q * (s-1) ≤ mass x + internal y J q + p*(s-1) := by
  have r : 0 ≤ s-1 := by have := h.lo; have := h.many; omega
  have nn := mass_nn x
  rcases le_total q p with lo|lo
  · have w := mul_le_mul_of_nonneg_right lo r
    have := internal_nn h.yp e
    omega
  · have eq := slack_sum e p
    have z : 0 ≤ ∑ i ∈ J, y i * (p-y i) :=
      sum_nonneg fun i hi => mul_nonneg (h.yp i).le (sub_nonneg.mpr (bd i hi))
    have w := mul_nonneg (sub_nonneg.mpr hi.le) (sub_nonneg.mpr lo)
    linarith only [eq,z,w,nn]

private lemma one_step (h : Layout x y s t) {J : Finset I} (cnt : 2 ≤ J.card)
    {p : ℤ} (hp : 0 < p) (eq : t = s+p) (lo : ∀ i, p ≤ y i)
    (up : ∀ i, y i ≤ p+1) :
    p ≤ mass x + ∑ i ∈ J, y i * (p+1-y i) := by
  have hn : ∀ i, 0 ≤ y i * (p+1-y i) := fun i =>
    mul_nonneg (h.yp i).le (sub_nonneg.mpr (up i))
  by_cases small : ∃ i ∈ J, y i = p
  · obtain ⟨i,hi,yi⟩ := small
    have a : y i * (p+1-y i) ≤ ∑ j ∈ J, y j * (p+1-y j) :=
      single_le_sum (fun j _ => hn j) hi
    rw [yi] at a
    have := mass_nn x
    rw [show p*(p+1-p) = p by ring] at a
    omega
  · have low : ∀ i ∈ J, p ≤ y i - 1 := by
      intro i hi
      have := lo i
      have ne : y i ≠ p := fun e => small ⟨i,hi,e⟩
      omega
    have a := two_more (fun i => y i - 1) hp.le cnt low
    have b : (∑ i ∈ J, (y i - 1)) ≤ ∑ i, (y i - 1) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ J) (fun i _ _ => by have := h.yp i; omega)
    have w := a.trans b
    simp only [sum_sub_distrib,h.ty,sum_const,card_univ,nsmul_eq_mul,mul_one] at w
    have z : 0 ≤ ∑ i ∈ J, y i * (p+1-y i) := sum_nonneg fun i _ => hn i
    have := h.mass_lower
    omega

private lemma omitted_small (h : Layout x y s t) {J : Finset I} (cnt : 2 ≤ J.card)
    (e : ∑ i ∈ J, y i = q) (hi : s-1 < q) {p : ℤ} (hp : 0 < p) (ep : t = q+p)
    (lo : ∀ i, p ≤ y i) (up : ∀ i, y i ≤ p+1) :
    q * (s-1) ≤ mass x + internal y J q + p*(s-1) := by
  have eq := slack_sum e (p+1)
  have z : 0 ≤ ∑ i ∈ J, y i * (p+1-y i) :=
    sum_nonneg fun i _ => mul_nonneg (h.yp i).le (sub_nonneg.mpr (up i))
  have w := mass_nn x
  by_cases hs : s = q
  · rw [← hs] at ep eq ⊢
    have g := one_step h cnt hp ep lo up
    linarith only [eq,g]
  · have a := two_more y hp.le cnt (fun i _ => lo i)
    rw [e] at a
    have g := mul_nonneg (show 0 ≤ q-s-1 by omega) (show 0 ≤ q-p by omega)
    linarith only [eq,z,w,g,a]

lemma Layout.many_cut (h : Layout x y s t) {J : Finset I} (cnt : 2 ≤ J.card)
    (e : ∑ i ∈ J, y i = q) :
    q * (s-1) ≤ mass x + internal y J q + (t-q) * min (s-1) q := by
  classical
  by_cases low : q ≤ s-1
  · rw [min_eq_right low]
    exact full_cut h e
  rw [min_eq_left (le_of_not_ge low)]
  have ex : (∑ i ∈ Jᶜ, y i) = t - q := by
    have := sum_add_sum_compl J y
    rw [e,h.ty] at this
    omega
  have nn : 0 ≤ t-q := ex ▸ sum_nonneg fun i _ => (h.yp i).le
  by_cases z : t-q = 0
  · have := full_cut h e
    rw [z,zero_mul] at this ⊢
    exact this
  by_cases bd : ∀ i ∈ J, y i ≤ t-q
  · exact omitted_large h e (by omega) _ bd
  push Not at bd
  obtain ⟨j,_,hj⟩ := bd
  have lo : ∀ i, t-q ≤ y i := fun i => by have := h.by' j i; omega
  have not_empty : Jᶜ.Nonempty := by
    by_contra hc
    rw [not_nonempty_iff_eq_empty.mp hc,sum_empty] at ex
    omega
  obtain ⟨i,hi⟩ := not_empty
  have l : y i ≤ t-q := by rw [← ex]; exact single_le_sum (fun a _ => (h.yp a).le) hi
  have up : ∀ j, y j ≤ t-q+1 := fun j => by have := h.by' j i; omega
  exact omitted_small h cnt e (by omega) (by omega) (by omega) lo up

end Zykov
