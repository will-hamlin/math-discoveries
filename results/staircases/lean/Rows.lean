import Common

namespace Stairs

open Multiset
open scoped Classical

def core (x : Rows) := x.dedup
def copies (x : Rows) := x - core x

@[simp] theorem mem_core {i : ℕ} {x : Rows} : i ∈ core x ↔ i ∈ x := by
  simp [core]

theorem core_nd (x : Rows) : (core x).Nodup := nodup_dedup x

@[simp] theorem card_core (x : Rows) : (core x).card = score x := rfl

theorem parts (x : Rows) : core x + copies x = x := by
  rw [add_comm]; exact Multiset.sub_add_cancel (dedup_le _)

theorem parts_unique {D E : Rows} (hd : D.Nodup) (he : E ⊆ D) :
    core (D + E) = D ∧ copies (D + E) = E := by
  have h : core (D + E) = D := by
    apply le_antisymm
    · rw [Multiset.le_iff_subset (core_nd _)]
      intro i hi
      exact (mem_add.mp (mem_core.mp hi)).elim id (fun a => he a)
    · rw [Multiset.le_iff_subset hd]
      intro i hi
      exact mem_core.mpr (mem_add.mpr (.inl hi))
  refine ⟨h, ?_⟩
  have z := parts (D + E)
  rw [h] at z
  exact add_left_cancel z

theorem copies_sub (x : Rows) : copies x ⊆ core x := by
  intro i hi
  rw [mem_core]
  exact (parts x) ▸ (mem_add.mpr (Or.inr hi) : i ∈ core x + copies x)

@[simp] theorem size_zero : size 0 = 0 := rfl
@[simp] theorem size_one (i : ℕ) : size {i} = lengthOf i := by simp [size]
@[simp] theorem size_add (x y : Rows) : size (x+y) = size x + size y := by
  simp [size]

theorem size_parts (x : Rows) : size (core x) + size (copies x) = size x := by
  rw [← size_add, parts]

theorem card_le_size (x : Rows) : x.card ≤ size x := by
  induction x using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [← Multiset.singleton_add, card_add, card_singleton, size_add, size_one]
    unfold lengthOf
    omega

theorem size_eq_zero {x : Rows} (h : size x = 0) : x = 0 :=
  Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero ((card_le_size x).trans_eq h))

theorem size_mono {x y : Rows} (h : x ≤ y) : size x ≤ size y := by
  obtain ⟨z, rfl⟩ := Multiset.le_iff_exists_add.mp h
  simp

theorem eq_of_sub_size {x y : Rows} (h : x ≤ y) (hne : size y ≤ size x) : x = y := by
  obtain ⟨z, rfl⟩ := Multiset.le_iff_exists_add.mp h
  rw [size_add] at hne
  rw [size_eq_zero (x := z) (by omega), add_zero]

theorem piece_le {x : Rows} {i : ℕ} (h : i ∈ x) : lengthOf i ≤ size x := by
  rw [← size_one]; exact size_mono (singleton_le.mpr h)

theorem oldsize (i : ℕ) : size (old i) + 1 = lengthOf i := by
  unfold old
  split <;> simp only [size_zero,size_one,lengthOf] <;> omega

theorem size_adds {x y : Rows} (h : adds x y) : size y = size x + 1 := by
  obtain ⟨i,h⟩ := h
  have h' := congrArg size h
  rw [size_add, size_add, size_one] at h'
  have := oldsize i
  omega

theorem finite_level (q r : ℕ) : Finite (Level q r) := by
  let f : Level q r → (Fin (2*q+1) → Fin (q+1)) :=
    fun x i => ⟨x.val.count i.val, by
      have := (count_le_card i.val x.val).trans (card_le_size x.val)
      have := this.trans_eq x.property.1
      omega⟩
  apply Finite.of_injective f
  intro x y h
  apply Subtype.ext
  apply Multiset.ext.mpr
  intro i
  by_cases hi : i < 2*q+1
  · exact congrArg Fin.val (congrFun h ⟨i,hi⟩)
  have hx (a : Level q r) : i ∉ a.val := by
    intro hm
    have := (piece_le hm).trans_eq a.property.1
    unfold lengthOf at this
    omega
  rw [count_eq_zero_of_notMem (hx x), count_eq_zero_of_notMem (hx y)]

/-- The cost of the first n row codes, hence of the balanced staircases. -/
def floorCost (n : ℕ) := ∑ i ∈ Finset.range n, lengthOf i
theorem floor_succ (n) : floorCost (n+1) = floorCost n + lengthOf n :=
  Finset.sum_range_succ _ _

theorem floor_step (n) : floorCost (n+2) = floorCost n + n + 2 := by
  rw [floor_succ, floor_succ]
  unfold lengthOf
  omega

theorem floor_even (k) : floorCost (2*k) = k*(k+1) := by
  induction k with
  | zero => simp [floorCost]
  | succ k ih => rw [Nat.mul_succ, floor_step, ih]; ring

theorem floor_odd (k) : floorCost (2*k+1) = (k+1)^2 := by
  rw [floor_succ, floor_even, show lengthOf (2*k) = k+1 by unfold lengthOf; omega]
  ring

theorem floor_mono {r t : ℕ} (h : r ≤ t) : floorCost r ≤ floorCost t := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [floor_succ]; omega

theorem floor_lower (s : Finset ℕ) : floorCost s.card ≤ ∑ i ∈ s, lengthOf i := by
  suffices ∀ n : ℕ, ∀ t : Finset ℕ, t.card = n → floorCost n ≤ ∑ i ∈ t, lengthOf i from
    this _ s rfl
  intro n
  induction n with
  | zero => intros; simp [floorCost]
  | succ n ih =>
    intro t hc
    have hh : ∃ i ∈ t, n ≤ i := by
      by_contra! he
      have hx : t ⊆ Finset.range n := fun i h => Finset.mem_range.mpr (he i h)
      have := Finset.card_le_card hx
      rw [Finset.card_range] at this
      omega
    obtain ⟨i,hi,hn⟩ := hh
    have ht := ih (t.erase i) (by rw [Finset.card_erase_of_mem hi, hc]; omega)
    rw [floor_succ, ← Finset.sum_erase_add t lengthOf hi]
    exact Nat.add_le_add ht (by unfold lengthOf; omega)

theorem floor_nd {x : Rows} (h : x.Nodup) : floorCost x.card ≤ size x :=
  floor_lower ⟨x,h⟩

theorem floor_score (x : Rows) : floorCost (score x) ≤ size x :=
  (floor_nd (core_nd x)).trans (size_mono (dedup_le x))

theorem score_bound {x : Rows} {r : ℕ} (h : size x < floorCost (r+1)) :
    score x ≤ r := by
  by_contra! hx
  exact (not_le.mpr h) ((floor_mono hx).trans (floor_score x))

theorem missing {x : Rows} {i : ℕ} (h : i ∉ x) :
    floorCost (score x+1) ≤ size (core x) + lengthOf i := by
  have hh : ({i} + core x : Rows).Nodup := by
    rw [singleton_add, nodup_cons]
    exact ⟨mt mem_core.mp h, core_nd _⟩
  have t := floor_nd hh
  rw [card_add,card_singleton,card_core,Nat.add_comm 1 (score x),size_add,size_one] at t
  omega

end Stairs

