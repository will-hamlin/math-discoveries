import Separation

/-! Large ranks of starts with small source rows force additional payments beyond width m. -/

namespace Chomp.Scale
open Finset
open scoped Classical
noncomputable section

variable {r p y m n q : ℕ}

def retiring (m : ℕ) := (range m).filter Retires
def births (m n : ℕ) := (retiring m).image (f n)
def fee (m i : ℕ) := 6*i - 4*m

theorem retiring_count (m : ℕ) : (retiring m).card + I m = m :=
  (card_filter_add_card_filter_not (s := range m) Retires).trans (card_range _)

theorem birth_info (hm : 2*m ≤ n+1) (h : r ∈ retiring m) :
    r < m ∧ f n r ≤ n ∧ Start (f n r) r := by
  obtain ⟨hr,p,a⟩ := mem_filter.mp h
  have l := mem_range.mp hr
  have := future_freeze a
  have := row_ceiling r
  rw [freeze a (show p ≤ n by omega)]
  exact ⟨l,by omega,a⟩

theorem birth_mem (hm : 2*m ≤ n+1) (h : p ∈ births m n) :
    p ∈ (widths n).toFinset ∧ ∃ r < m, Start p r := by
  obtain ⟨r,hr,rfl⟩ := mem_image.mp h
  obtain ⟨l,u,a⟩ := birth_info hm hr
  have := a.1
  exact ⟨width_mem.mpr ⟨⟨by omega,by omega⟩,outer_iff.mp ⟨r,a⟩⟩,r,l,a⟩

theorem start_before (a : Outer y) (h : p < y) : A p < A y := by
  obtain ⟨r,b⟩ := a
  have := start_rank b
  have := A_mono (show p ≤ y-1 by omega)
  omega

theorem ranks_inj (hm : 2*m ≤ n+1) : Set.InjOn A ↑(births m n) := by
  intro p hp y hy e
  obtain ⟨_,r,_,a⟩ := birth_mem hm hp
  obtain ⟨_,s,_,b⟩ := birth_mem hm hy
  rcases lt_trichotomy p y with l | l | l
  · have := start_before ⟨s,b⟩ l
    omega
  · exact l
  · have := start_before ⟨r,a⟩ l
    omega

theorem ranks_count (hm : 2*m ≤ n+1) :
    ((births m n).image A).card + I m = m := by
  have sub : retiring m ⊆ range n := by
    intro r h
    have := (birth_info hm h).1
    exact mem_range.mpr (by omega)
  rw [card_image_of_injOn (ranks_inj hm),births,card_image_of_injOn (column_one sub),retiring_count]

/-- A sum over distinct positive ranks dominates the initial segment.
The proof incorporates the elementary sum of the linear lower envelope. -/
theorem fee_square (m : ℕ) (S : Finset ℕ) (pos : ∀ i ∈ S, 0 < i) :
    (3*S.card-2*m)^2 ≤ 3 * ∑ i ∈ S, fee m i := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : S.Nonempty
    · let j := S.max' h
      have hj : j ∈ S := S.max'_mem h
      have le : S ⊆ Ico 1 (j+1) := by
        intro i hi
        have mx : i ≤ j := le_max' S i hi
        exact mem_Ico.mpr ⟨pos i hi,by omega⟩
      have b := card_le_card le
      rw [Nat.card_Ico] at b
      have ub := ih (S.erase j) (erase_ssubset hj) (fun i hi => pos i (mem_erase.mp hi).2)
      have dim : S.card = (S.erase j).card+1 := (card_erase_add_one hj).symm
      have d : 3*S.card-2*m ≤ 3*(S.erase j).card-2*m+3 := by omega
      have c : 6*(3*(S.erase j).card-2*m) + 9 ≤ 3*fee m j ∨ 3*S.card-2*m ≤ 2 := by
        unfold fee
        omega
      rw [← add_sum_erase _ _ hj]
      rcases c with c | c
      · nlinarith [Nat.mul_le_mul d d]
      · by_cases z : 3*S.card-2*m = 0
        · rw [z]
          simp
        have a : 2*(3*S.card-2*m) ≤ fee m j := by unfold fee; omega
        nlinarith [Nat.mul_le_mul_left (3*S.card-2*m) c]
    · rw [not_nonempty_iff_eq_empty.mp h]
      simp

theorem late_square (hm : 2*m ≤ n+1) :
    (m - 3*I m)^2 + 3*spent m ≤ 3*spent n := by
  let R := (births m n).image A
  have pos : ∀ i ∈ R, 0 < i := by
    intro i h
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    obtain ⟨_,r,_,a⟩ := birth_mem hm hp
    have := start_rank a
    omega
  have sum1 : (∑ i ∈ R, fee m i) ≤ ∑ p ∈ births m n, fee m (A p) := by
    unfold R
    rw [sum_image (ranks_inj hm)]
  have sub : births m n ⊆ (widths n).toFinset := fun _ h => (birth_mem hm h).1
  let due := fun p => if p ≤ m then 0 else cost p
  have sum2 : (∑ p ∈ births m n, fee m (A p)) ≤ ∑ p ∈ (widths n).toFinset, due p := by
    refine le_trans ?_ (sum_le_sum_of_subset sub)
    apply sum_le_sum
    intro p h
    obtain ⟨_,r,l,a⟩ := birth_mem hm h
    have := (cost_large a).2
    have := (rank_bounds a).1
    unfold fee due
    split <;> omega
  have parts : (∑ p ∈ (widths n).toFinset, due p) + spent m = spent n := by
    have e : (widths m).toFinset = (widths n).toFinset.filter (fun p => p ≤ m) := by
      ext p
      rw [mem_filter,width_mem,width_mem]
      exact ⟨fun ⟨⟨l,u⟩,a⟩ => ⟨⟨⟨l,by omega⟩,a⟩,by omega⟩,
        fun ⟨⟨⟨l,_⟩,a⟩,u⟩ => ⟨⟨l,by omega⟩,a⟩⟩
    unfold spent
    rw [e,sum_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro p _
    unfold due
    split <;> simp
  have a : R.card + I m = m := ranks_count hm
  have b := fee_square m R pos
  rw [show m-3*I m = 3*R.card-2*m by omega]
  omega

end
end Chomp.Scale
