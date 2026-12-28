import Zykov.Rows

/-! Split each row as evenly as possible, putting surplus vertices at
opposite ends. Only the resulting balance conditions matter. -/

namespace Zykov
open Finset
variable {I : Type*} [Fintype I]

def balanced (x : I → ℤ) := ∀ i j, x i ≤ x j + 1

structure Layout (x y : I → ℤ) (s t : ℤ) : Prop where
  many : 3 ≤ (Fintype.card I : ℤ)
  le : s ≤ t
  xp : ∀ i, 0 < x i
  yp : ∀ i, 0 < y i
  sx : ∑ i, x i = s
  ty : ∑ i, y i = t
  bx : balanced x
  by' : balanced y
  bz : balanced (fun i => x i + y i)

omit [Fintype I] in
lemma take_subset {S : Finset I} {k : ℤ} (lo : 0 ≤ k) (hi : k ≤ (S.card : ℤ)) :
    ∃ T ⊆ S, (T.card : ℤ) = k := by
  obtain ⟨T,h,e⟩ := exists_subset_card_eq (s := S) (n := k.toNat) (by omega)
  exact ⟨T,h,by omega⟩

private lemma surplus [DecidableEq I] {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : a ≤ (Fintype.card I : ℤ)) (hB : b ≤ (Fintype.card I : ℤ)) :
    ∃ A B : Finset I, (A.card : ℤ) = a ∧ (B.card : ℤ) = b ∧
      (B ⊆ Aᶜ ∨ Aᶜ ⊆ B) := by
  obtain ⟨A,_,ea⟩ := take_subset (S := (univ : Finset I)) ha (by simpa using hA)
  by_cases h : b ≤ (Aᶜ.card : ℤ)
  · obtain ⟨B,sub,eb⟩ := take_subset hb h
    exact ⟨A,B,ea,eb,Or.inl sub⟩
  · obtain ⟨B,sub,_,eb⟩ := exists_subsuperset_card_eq (n := b.toNat) (subset_univ Aᶜ)
      (by omega) (by rw [card_univ]; omega)
    exact ⟨A,B,ea,by omega,Or.inr sub⟩

private lemma extras_sum [DecidableEq I] {m : ℤ} {A : Finset I}
    (cnt : (A.card : ℤ) = m % (Fintype.card I : ℤ)) :
    ∑ i, (m / (Fintype.card I : ℤ) + if i ∈ A then (1 : ℤ) else 0) = m := by
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,sum_ite_mem,univ_inter]
  simp [cnt,add_comm,Int.emod_add_mul_ediv]

lemma layout_exists (I : Type*) [Fintype I] {s t : ℤ}
    (many : 3 ≤ (Fintype.card I : ℤ)) (enough : (Fintype.card I : ℤ) ≤ s) (le : s ≤ t) :
    ∃ x y : I → ℤ, Layout x y s t := by
  classical
  let a : ℤ := Fintype.card I
  have pos : 0 < a := by unfold a; omega
  have sp : 1 ≤ s / a := (Int.le_ediv_iff_mul_le pos).mpr (by rw [one_mul]; exact enough)
  have tp : 1 ≤ t / a := (Int.le_ediv_iff_mul_le pos).mpr
    (by rw [one_mul]; exact enough.trans le)
  obtain ⟨A,B,ea,eb,sub⟩ := surplus (I := I) (Int.emod_nonneg s pos.ne')
    (Int.emod_nonneg t pos.ne') (Int.emod_lt_of_pos s pos).le (Int.emod_lt_of_pos t pos).le
  let x := fun i => s / a + if i ∈ A then (1 : ℤ) else 0
  let y := fun i => t / a + if i ∈ B then (1 : ℤ) else 0
  refine ⟨x,y,many,le,?_,?_,extras_sum ea,extras_sum eb,?_,?_,?_⟩
  · intro i; unfold x; split <;> omega
  · intro i; unfold y; split <;> omega
  · intro i j; unfold x; split_ifs <;> omega
  · intro i j; unfold y; split_ifs <;> omega
  · intro i j
    dsimp only [x,y]
    have h : ¬(i ∈ A ∧ i ∈ B ∧ j ∉ A ∧ j ∉ B) := by
      rintro ⟨ai,bi,aj,bj⟩
      rcases sub with h|h
      · exact mem_compl.mp (h bi) ai
      · exact bj (h (mem_compl.mpr aj))
    split_ifs <;> grind

variable {x y : I → ℤ} {s t : ℤ}

lemma Layout.nonempty (h : Layout x y s t) : Nonempty I :=
  Fintype.card_pos_iff.mp (by have := h.many; omega)

lemma Layout.lo (h : Layout x y s t) : (Fintype.card I : ℤ) ≤ s := by
  have e : ∑ _ : I, (1 : ℤ) ≤ ∑ i, x i :=
    sum_le_sum fun i _ => by have := h.xp i; omega
  simpa [h.sx] using e

lemma same_index_bound (bx : balanced x) (by' : balanced y)
    (sx : ∑ i, x i = s) (ty : ∑ i, y i = t) (h : s ≤ t + 1) (i : I) :
    x i ≤ y i + 1 := by
  classical
  by_contra bad
  have le : ∀ j, y j + (if i = j then 2 else 0) ≤ x j := by
    intro j
    have := bx i j
    have := by' j i
    split <;> grind
  have e := sum_le_sum (s := univ) (fun j _ => le j)
  simp [sum_add_distrib,sx,ty] at e
  omega

lemma Layout.all_cross (h : Layout x y s t) (i j : I) : x i - 1 ≤ y j := by
  by_contra bad
  have hh : ∀ k, y k ≤ x k := fun k => by have := h.bx i k; have := h.by' k j; omega
  have ht : y i < x i := by have := h.by' i j; omega
  have e := sum_lt_sum (s := univ) (fun k _ => hh k) ⟨i,mem_univ i,ht⟩
  rw [h.sx,h.ty] at e
  exact e.not_ge h.le

end Zykov
