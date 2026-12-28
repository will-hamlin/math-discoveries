import Boundary

namespace Stairs
open Finset
open scoped Classical

theorem min_range (n : ℕ) : Minimal n (range n) :=
  ⟨card_range n, rfl⟩

theorem large_mem {s : Finset ℕ} {n : ℕ} (h : n < s.card) :
    ∃ i ∈ s, n ≤ i := by
  by_contra! hh
  have ht : s ⊆ range n := fun i hi => mem_range.mpr (hh i hi)
  have hc := card_le_card ht
  rw [card_range] at hc
  omega

theorem first_two {s : Finset ℕ} {n : ℕ} (h : Minimal n s) (hn : 2 ≤ n) :
    range 2 ⊆ s := by
  intro i hi
  by_contra hh
  have ht : s ⊆ range 2 := by
    intro j hj
    have hb := cheaper h hj hh
    rw [mem_range] at hi ⊢
    unfold lengthOf at hb
    omega
  have eq := Finset.eq_of_subset_of_card_le ht (by rw [card_range,h.1]; exact hn)
  exact hh (eq.symm ▸ hi)

def listsAll (n : ℕ) (c : Finset (Finset ℕ)) : Prop := ∀ s, s ∈ c ↔ Minimal n s

theorem lists_even (k : ℕ) : listsAll (2*k) {range (2*k)} := by
  intro s
  rw [mem_singleton]
  constructor
  · rintro rfl; exact min_range _
  intro hs
  apply Finset.eq_of_subset_of_card_le _ (by rw [card_range,hs.1])
  intro i hi
  rw [mem_range]
  by_contra! big
  have ht : range (2*k) ⊆ s := by
    intro j hj
    by_contra hm
    have hb := cheaper hs hi hm
    rw [mem_range] at hj
    unfold lengthOf at hb
    omega
  have eq := Finset.eq_of_subset_of_card_le ht (by rw [card_range,hs.1])
  have := mem_range.mp (show i ∈ range (2*k) from eq.symm ▸ hi)
  omega

def oddChoices (k : ℕ) : Finset (Finset ℕ) :=
  {range (2*k+1),insert (2*k+1) (range (2*k))}

theorem odd_count (k : ℕ) : (oddChoices k).card = 2 := by
  have hn : range (2*k+1) ≠ insert (2*k+1) (range (2*k)) := by
    intro h
    have t : 2*k+1 ∈ range (2*k+1) := by rw [h]; exact mem_insert_self _ _
    exact notMem_range_self t
  simp [oddChoices, hn]

theorem lists_odd (k : ℕ) : listsAll (2*k+1) (oddChoices k) := by
  intro s
  rw [oddChoices, mem_insert, mem_singleton]
  constructor
  · rintro (rfl|rfl)
    · exact min_range _
    · have hz : 2*k+1 ∉ range (2*k) := by simp
      constructor
      · rw [card_insert_of_notMem hz, card_range]
      · change (∑ i ∈ insert (2*k+1) (range (2*k)), lengthOf i) = _
        rw [sum_insert hz, floor_succ, ← show floorCost (2*k) = ∑ i ∈ range (2*k), lengthOf i from rfl]
        unfold lengthOf
        omega
  intro hs
  obtain ⟨i,hi,hi'⟩ := large_mem (s := s) (n := 2*k) (by rw [hs.1];omega)
  have ht : range (2*k) ⊆ s := by
    intro j hj
    by_contra hm
    have hb := cheaper hs hi hm
    rw [mem_range] at hj
    unfold lengthOf at hb
    omega
  have hu : s = insert i (range (2*k)) := by
    symm
    apply Finset.eq_of_subset_of_card_le (insert_subset hi ht)
    rw [hs.1,card_insert_of_notMem (by simp;omega),card_range]
  by_cases he : i = 2*k
  · left
    rw [hu,he,range_add_one]
  right
  have hm : 2*k ∉ s := by rw [hu]; simp [Ne.symm he]
  have hb := cheaper hs hi hm
  unfold lengthOf at hb
  have eq : i = 2*k+1 := by omega
  rw [hu,eq]

end Stairs

