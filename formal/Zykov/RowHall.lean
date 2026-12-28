import Zykov.Rows

/-! A low-degree criterion for the two-row host. -/

namespace Zykov
open Finset Sum
variable {I : Type*} [Fintype I] [DecidableEq I]

omit [Fintype I] [DecidableEq I] in
lemma more {g : I → ℤ} (h : ∀ i, 0 ≤ g i) {S T : Finset I} (sub : S ⊆ T) :
    ∑ i ∈ S, g i ≤ ∑ i ∈ T, g i :=
  sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => h i)

lemma off_sum {g : I → ℤ} (hn : ∀ i, 0 ≤ g i) {p : I} {S : Finset I}
    (h : ∀ i, i ≠ p → i ∈ S) : (∑ i, g i) - g p ≤ ∑ i ∈ S, g i := by
  rw [← sum_erase_eq_sub (mem_univ p)]
  exact more hn (fun i hi => h i (mem_erase.mp hi).1)

variable {x y : I → ℤ} {b : I ⊕ I → ℤ}

/-- If every column demand is at most the total top demand, and the top
demand is at most the bottom demand, independent sets satisfy weighted Hall. -/
lemma row_hall (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (bn : ∀ i, 0 ≤ b i)
    (small : ∀ i, b (inl i) + b (inr i) ≤ ∑ j, b (inl j))
    (bal : (∑ i, b (inl i)) ≤ ∑ i, b (inr i))
    (S : Finset (I ⊕ I)) (dis : Disjoint S (nbr (cap x y) S)) :
    ∑ i ∈ S, b i ≤ ∑ j ∈ nbr (cap x y) S, b j := by
  let N := nbr (cap x y) S
  have xn := fun i => bn (inl i)
  have yn := fun i => bn (inr i)
  have Xlb : 0 ≤ ∑ i ∈ xs N, b (inl i) := sum_nonneg fun i _ => xn i
  have Ylb : 0 ≤ ∑ i ∈ ys N, b (inr i) := sum_nonneg fun i _ => yn i
  have coverY : ∀ p, inl p ∈ S → ∀ i, i ≠ p → i ∈ ys N := by
    intro p hp i ne
    exact mem_ys.mpr (mem_nbr.mpr ⟨inl p,hp,by simp [cap,Ne.symm ne,mul_pos (hx p) (hy i)]⟩)
  change _ ≤ ∑ j ∈ N, b j
  rw [split_rows N]
  by_cases bot : ∃ p, inr p ∈ S
  · obtain ⟨p,hp⟩ := bot
    have nx : ∀ i, i ≠ p → i ∈ xs N := by
      intro i ne
      exact mem_xs.mpr (mem_nbr.mpr ⟨inr p,hp,by simp [cap,Ne.symm ne,mul_pos (hy p) (hx i)]⟩)
    have ny : ∀ i, i ≠ p → i ∈ ys N := by
      intro i ne
      exact mem_ys.mpr (mem_nbr.mpr ⟨inr p,hp,by simp [cap,Ne.symm ne,mul_pos (hy p) (hy i)]⟩)
    have sub : S ⊆ {inl p, inr p} := by
      rintro (i|i) hi
      · have e : i = p := by
          by_contra ne
          exact disjoint_left.mp dis hi (mem_xs.mp (nx _ ne))
        simp [e]
      · have e : i = p := by
          by_contra ne
          exact disjoint_left.mp dis hi (mem_ys.mp (ny _ ne))
        simp [e]
    have h := more bn sub
    simp at h
    have := off_sum xn nx
    have := off_sum yn ny
    have := small p
    omega
  · have nil : ys S = ∅ := by
      ext i
      simp only [mem_ys,notMem_empty,iff_false]
      exact fun e => bot ⟨i,e⟩
    rw [split_rows S,nil,sum_empty,add_zero]
    by_cases ht : ∃ p, inl p ∈ S
    · obtain ⟨p,hp⟩ := ht
      by_cases two : ∃ q, inl q ∈ S ∧ q ≠ p
      · obtain ⟨q,hq,ne⟩ := two
        have allY : univ ⊆ ys N := by
          intro i _
          by_cases h : i = p
          · exact coverY q hq i (by rw [h]; exact ne.symm)
          exact coverY p hp i h
        have := more xn (subset_univ (xs S))
        have := more yn allY
        omega
      · have sub : xs S ⊆ {p} := by
          intro q hq
          exact mem_singleton.mpr (by by_contra ne; exact two ⟨q,mem_xs.mp hq,ne⟩)
        have h := more xn sub
        rw [sum_singleton] at h
        have := off_sum yn (coverY p hp)
        have := small p
        omega
    · have z : xs S = ∅ := by
        ext i
        simp only [mem_xs,notMem_empty,iff_false]
        exact fun e => ht ⟨i,e⟩
      rw [z,sum_empty]
      omega

private lemma big_enough {a b p q : ℤ} (ha : 0 < a) (hb : 0 < b)
    (h : p ≤ 1 ∨ q ≤ 1) : min (a*p) (b*q) ≤ a*b := by
  rcases h with h|h
  · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left (by omega) ha.le)
  · rw [mul_comm a b]
    exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_left (by omega) hb.le)

/-- At the low endpoint all columns except possibly one have residual
degree at most one. Thus capacities impose no extra restriction. -/
lemma low_cut_test (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) {d : ℤ} {r : I → ℤ}
    (hr : ∀ i, d + 1 - (x i + y i) = r i) (rn : ∀ i, 0 ≤ r i)
    (one : ∀ i j, i ≠ j → r i ≤ 1 ∨ r j ≤ 1)
    (small : ∀ i, (x i + y i) * r i ≤ ∑ j, x j * r j)
    (bal : (∑ i, x i * r i) ≤ ∑ i, y i * r i) :
    cuts (cap x y) (want x y d) (want x y d) := by
  have bn : ∀ u, 0 ≤ want x y d u := by
    rintro (i|i) <;> simp only [want,weight,col,Sum.elim_inl,Sum.elim_inr,id,hr]
    · exact mul_nonneg (hx i).le (rn i)
    · exact mul_nonneg (hy i).le (rn i)
  apply cuts_of_hall (host_nn hx hy) (host_sym x y) bn
  · rintro (i|i) (j|j)
    · simp [cap]
    all_goals
      simp only [cap,want,weight,col,Sum.elim_inl,Sum.elim_inr,id,hr]
      by_cases h : i = j
      · simp [h]
      rw [if_neg h]
      intro _
    · exact big_enough (hx i) (hy j) (one i j h)
    · exact big_enough (hy i) (hx j) (one i j h)
    · exact big_enough (hy i) (hy j) (one i j h)
  · apply row_hall hx hy bn
    · intro i
      simpa [want,col,weight,hr,add_mul] using small i
    · simpa [want,col,weight,hr] using bal

end Zykov
