import Sandwich

/-!
Finite counts for the complement of the start widths.
The basic estimates in this file are included for self-containment.
-/

namespace Chomp.Scale
open Finset
open scoped Classical
noncomputable section

def diagSet (x : ℕ) := (range x).filter (fun i => D i ≤ x)
def M (x : ℕ) := (diagSet x).card

variable {i j n p q r s t x y : ℕ}

theorem mem_diagSet : i ∈ diagSet x ↔ D i ≤ x := by
  have := diagonal_gt i
  simp only [diagSet, mem_filter, mem_range]
  omega

theorem complement (x : ℕ) : M x + A x = x := by
  have he : diagSet x = (small x).toFinset := by
    ext
    simp [diagSet,small]
  have hd : (small x).Nodup := distinct_select List.nodup_range
  unfold M A
  rw [he, List.toFinset_card_of_nodup hd, middle_count]
  exact width_partition x

theorem A_mono (h : x ≤ y) : A x ≤ A y := by
  have sub : (widths x).toFinset ⊆ (widths y).toFinset := by
    intro z hz
    obtain ⟨⟨l,u⟩,e⟩ := width_mem.mp hz
    exact width_mem.mpr ⟨⟨l,by omega⟩,e⟩
  have := card_le_card sub
  rwa [width_card,width_card] at this

theorem A_step (x : ℕ) : A (x+1) = A x + if Outer (x+1) then 1 else 0 := by
  by_cases a : Outer (x+1)
  · have he : (widths (x+1)).toFinset = insert (x+1) (widths x).toFinset := by
      ext y
      rw [width_mem,mem_insert,width_mem]
      constructor
      · rintro ⟨⟨l,u⟩,w⟩
        by_cases h : y = x+1
        · exact .inl h
        exact .inr ⟨⟨l,by omega⟩,w⟩
      · rintro (rfl | ⟨⟨l,u⟩,w⟩)
        · exact ⟨⟨by omega,by omega⟩,outer_iff.mp a⟩
        · exact ⟨⟨l,by omega⟩,w⟩
    have no : x+1 ∉ (widths x).toFinset := by
      intro h
      have := (width_mem.mp h).1.2
      omega
    unfold A
    rw [if_pos a, ← width_card, he, card_insert_of_notMem no, width_card]
  · have he : (widths (x+1)).toFinset = (widths x).toFinset := by
      ext y
      rw [width_mem,width_mem]
      constructor
      · rintro ⟨⟨l,u⟩,w⟩
        have : y ≠ x+1 := fun h => a (h ▸ outer_iff.mpr w)
        exact ⟨⟨l,by omega⟩,w⟩
      · rintro ⟨⟨l,u⟩,w⟩
        exact ⟨⟨l,by omega⟩,w⟩
    unfold A
    rw [if_neg a, ← width_card, he, width_card, Nat.add_zero]

theorem start_rank (a : Start p s) : A p = A (p-1)+1 := by
  have := a.1
  cases p with
  | zero => omega
  | succ p => rw [A_step,if_pos (show Outer (p+1) from ⟨s,a⟩),Nat.add_sub_cancel]

theorem rank_available (h : i ≤ A p) : ∃ x ≤ p, A x = i := by
  induction p with
  | zero => exact ⟨0,le_rfl,by have := A_le 0; omega⟩
  | succ p ih =>
    by_cases hp : i ≤ A p
    · obtain ⟨x,hx,rfl⟩ := ih hp
      exact ⟨x,by omega,rfl⟩
    exact ⟨p+1,le_rfl,by rw [A_step] at h ⊢; split at h <;> split <;> omega⟩

theorem half_A (t : ℕ) : 2*A t ≤ t := by
  have h : range ((t+1)/2) ⊆ diagSet t := by
    intro i hi
    have := mem_range.mp hi
    have := row_ceiling i
    exact mem_diagSet.mpr (by omega)
  have a := card_le_card h
  rw [card_range] at a
  have b := complement t
  unfold M at b
  omega

theorem third_A (t : ℕ) : t ≤ 3*A t+1 := by
  have sub : diagSet t ⊆ range ((t+A t+1)/2) := by
    intro i hi
    have lt := mem_range.mp (mem_filter.mp hi).1
    have d := mem_diagSet.mp hi
    have h1 := row_floor i
    have h2 := A_mono lt.le
    apply mem_range.mpr
    omega
  have := card_le_card sub
  rw [card_range] at this
  have h := complement t
  unfold M at *
  omega

theorem rank_bounds (a : Start p s) : 2*A p ≤ p ∧ p+1 ≤ 3*A p := by
  have := third_A (p-1)
  have := start_rank a
  have := a.1
  exact ⟨half_A p,by omega⟩

theorem start_injective (a : Start p s) (b : Start y s) : p = y :=
  (freeze a (le_max_left p y)).symm.trans (freeze b (le_max_right p y))

theorem reach (h : r ≤ q) : f q r ≤ q+r+1 := by
  have sub : Ico 1 (f q r) ⊆
      (range q).image (fun i => f i (min r i)) ∪ (range r).image (f q) := by
    intro y hy
    obtain ⟨pos,lt⟩ := mem_Ico.mp hy
    rw [mem_union]
    by_cases lo : y ≤ r
    · rcases openings pos with ⟨s,a⟩ | ⟨i,e⟩
      · have := a.1
        exact .inr (mem_image.mpr ⟨s,mem_range.mpr (by omega),freeze a (by omega)⟩)
      · have := diagonal_gt i
        exact .inl (mem_image.mpr ⟨i,mem_range.mpr (by omega),by
          rw [Nat.min_eq_right (show i ≤ r by omega)]
          exact e⟩)
    rcases cover h (show r < y by omega) lt with ⟨i,a,e⟩ | ⟨s,a,e⟩
    · exact .inl (mem_image.mpr ⟨i,mem_range.mpr (by omega),e⟩)
    · exact .inr (mem_image.mpr ⟨s,mem_range.mpr a,e⟩)
  have le := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add card_image_le card_image_le))
  rw [Nat.card_Ico,card_range,card_range] at le
  omega

end
end Chomp.Scale
