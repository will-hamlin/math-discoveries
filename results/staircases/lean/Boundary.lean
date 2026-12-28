import Stable
namespace Stairs
open Multiset
open scoped Classical

def Minimal (n : ℕ) (s : Finset ℕ) :=
  s.card = n ∧ size s.val = floorCost n

def Apart (s : Finset ℕ) (i j : ℕ) :=
  i ∈ s ∧ j ∈ s ∧ i ≠ j ∧ i+2 ≠ j ∧ j+2 ≠ i

def cut (s : Finset ℕ) (i : ℕ) := (s.erase i).val + old i

theorem cheaper {n : ℕ} {s : Finset ℕ} (hs : Minimal n s) {i j : ℕ}
    (hi : i ∈ s) (hj : j ∉ s) : lengthOf i ≤ lengthOf j := by
  have ha := floor_lower (insert j (s.erase i))
  have hz : j ∉ s.erase i := by simp [hj]
  have hp := Finset.card_pos.mpr ⟨i,hi⟩
  rw [Finset.card_insert_of_notMem hz, Finset.card_erase_of_mem hi,
      Nat.sub_add_cancel hp, hs.1, Finset.sum_insert hz] at ha
  have hv : ∑ l ∈ s, lengthOf l = floorCost n := hs.2
  have ht := s.add_sum_erase lengthOf hi
  omega

theorem closed_below {n : ℕ} {s : Finset ℕ} (hs : Minimal n s) {i : ℕ}
    (hi : i ∈ s) {j} (hj : j ∈ old i) : j ∈ s := by
  by_contra h
  have hl := cheaper hs hi h
  have ht := piece_le hj
  have := oldsize i
  omega

theorem cut_eq {s : Finset ℕ} {i : ℕ} (hi : i ∈ s) :
    (s.erase i).val + {i} = s.val := by
  rw [add_comm, singleton_add]
  have eq : Finset.cons i (s.erase i) (Finset.notMem_erase _ _) = s := by
    ext j; simp; grind
  exact congrArg Finset.val eq

theorem cut_step {s : Finset ℕ} {i : ℕ} (hi : i ∈ s) :
    cut s i + {i} = s.val + old i := by
  rw [cut,add_right_comm,cut_eq hi]

theorem cut_core {n : ℕ} {s : Finset ℕ} (h : Minimal n s) {i : ℕ}
    (hi : i ∈ s) : core (cut s i) = (s.erase i).val := by
  apply (parts_unique (s.erase i).nodup _).1
  intro j hj
  have he : j ≠ i := by
    unfold old at hj
    split_ifs at hj <;> simp at hj
    omega
  exact Finset.mem_erase.mpr ⟨he,closed_below h hi hj⟩

theorem old_le {i j : ℕ} {z : Rows} (h : i ≠ j) (hi : old i ≤ z) (hj : old j ≤ z) :
    old i + old j ≤ z := by
  by_cases a : i < 2
  · simpa [old,a] using hj
  by_cases b : j < 2
  · simpa [old,b] using hi
  have ha : old i = {i-2} := if_neg a
  have hb : old j = {j-2} := if_neg b
  rw [ha] at hi ⊢
  rw [hb] at hj ⊢
  rw [Multiset.le_iff_subset]
  · intro x hx
    exact (mem_add.mp hx).elim (fun hm => Multiset.subset_of_le hi hm)
      (fun hm => Multiset.subset_of_le hj hm)
  · rw [singleton_add,nodup_cons]
    exact ⟨by simp; omega, by simp⟩

theorem nd_plus {a : Rows} {i : ℕ} (h : (a + {i}).Nodup) : i ∉ a := by
  rw [add_comm, singleton_add, nodup_cons] at h
  exact h.1

/-- The union of an exceptional edge is a pair of balanced staircases.
    Each endpoint is obtained by taking a different corner away. -/
theorem union_of_exception {x y : Rows} (hx : Room x) (heq : score x = score y)
    (he : exceptional x y) :
    size x + 1 = floorCost (score x+1) ∧
    ∃ s i j, Minimal (score x+1) s ∧ Apart s i j ∧ x = cut s i ∧ y = cut s j := by
  obtain ⟨hne,z,⟨j,ej⟩,⟨i,ei⟩,hz⟩ := he
  have hij : i ≠ j := by
    rintro rfl
    exact hne (add_right_cancel (ej.symm.trans ei))
  obtain ⟨dx,ex⟩ := new_row ej hz.symm
  obtain ⟨dy,ey⟩ := new_row ei (heq.symm.trans hz.symm)
  have hi : i ∉ core z := nd_plus (dy ▸ core_nd y)
  have hj : j ∉ core z := nd_plus (dx ▸ core_nd x)
  have ni : old i ≤ copies z := by rw [ey]; exact le_add_left _ _
  have nj : old j ≤ copies z := by rw [ex]; exact le_add_left _ _
  have slim := old_le hij ni nj
  let u := core z + {i} + {j}
  have hu : u.Nodup := by
    unfold u
    rw [add_comm _ ({j} : Rows),singleton_add,nodup_cons]
    exact ⟨by simp [hj, Ne.symm hij],dy ▸ core_nd y⟩
  have hc : u.card = score x + 1 := by simp only [u,card_add,card_core,card_singleton,hz]
  have su : size u = size (core z) + size (old i + old j) + 2 := by
    simp only [u,size_add,size_one]
    have := oldsize i
    have := oldsize j
    omega
  have hs := size_parts z
  have hb := size_adds (x := z) (y := x) ⟨j,ej⟩
  have low := floor_nd hu
  rw [hc] at low
  have upper := size_mono slim
  unfold Room at hx
  have hmin : size u = floorCost (score x+1) := by omega
  have hclean : old i + old j = copies z := eq_of_sub_size slim (by omega)
  have es : copies x = old i := add_right_cancel (ex.symm.trans hclean.symm)
  have et : copies y = old j := by
    apply add_right_cancel (b := old i)
    rw [← ey,← hclean, add_comm]
  let s : Finset ℕ := ⟨u,hu⟩
  have si : i ∈ s := by change i ∈ u; simp [u]
  have sj : j ∈ s := by change j ∈ u; simp [u]
  have sep : Apart s i j := by
    refine ⟨si,sj,hij,?_,?_⟩
    · intro hh
      have t : i ∈ old j := by rw [← hh]; simp [old]
      exact hi (copies_sub z (Multiset.subset_of_le nj t))
    · intro hh
      have t : j ∈ old i := by rw [← hh]; simp [old]
      exact hj (copies_sub z (Multiset.subset_of_le ni t))
  refine ⟨by omega, s,i,j,⟨hc,hmin⟩,sep,?_,?_⟩
  · have hdx : core x = (s.erase i).val := by
      apply add_right_cancel (b := ({i} : Rows))
      rw [cut_eq si,dx]
      change _ = core z + {i} + {j}
      rw [add_right_comm]
    rw [cut,← hdx,← es,parts]
  · have hdy : core y = (s.erase j).val := by
      apply add_right_cancel (b := ({j} : Rows))
      rw [cut_eq sj,dy]
    rw [cut,← hdy,← et,parts]

theorem interior_regular {x y : Rows} (hx : Interior x) (heq : score x = score y) :
    adjacent x y ↔ regular x y := by
  rw [split_edge hx.room]
  have h : ¬ exceptional x y := fun e =>
    (Nat.ne_of_lt hx) (union_of_exception hx.room heq e).1
  simp [h]

end Stairs

