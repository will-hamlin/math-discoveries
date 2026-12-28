import Boundary
namespace Stairs
open Multiset
open scoped Classical

theorem cut_vertex {q r i : ℕ} {s : Finset ℕ} (h : Minimal (r+1) s)
    (hi : i ∈ s) (he : q+1 = floorCost (r+1)) :
    size (cut s i) = q ∧ score (cut s i) = r := by
  constructor
  · have t := size_adds (x := cut s i) (y := s.val) ⟨i,cut_step hi⟩
    rw [h.2] at t
    omega
  · rw [← card_core,cut_core h hi,Finset.card_val, Finset.card_erase_of_mem hi,h.1]
    omega

theorem cut_ne {s : Finset ℕ} {i j : ℕ} (h : Apart s i j) : cut s i ≠ cut s j := by
  obtain ⟨hi,hj,hij,_⟩ := h
  have e := height_adds (cut_step hi) i
  have f := height_adds (cut_step hj) i
  rw [if_pos rfl] at e
  rw [if_neg hij] at f
  intro he
  rw [he] at e
  omega

theorem cut_unique_aux {s t : Finset ℕ} {i j a b : ℕ} (h : Apart s i j)
    (k : Apart t a b) (h1 : cut s i = cut t a) (h2 : cut s j = cut t b) : i = a := by
  obtain ⟨hi,hj,hij,_⟩ := h
  obtain ⟨ha,hb,_⟩ := k
  have hu := height_adds (cut_step hi) i
  have hv := height_adds (cut_step hj) i
  have hw := height_adds (cut_step ha) i
  have hz := height_adds (cut_step hb) i
  by_contra hne
  rw [h1,if_pos rfl] at hu
  rw [h2,if_neg hij] at hv
  rw [if_neg hne] at hw
  have : height (cut t b) i ≤ height t.val i := by rw [hz]; omega
  omega

theorem Apart.symm {s : Finset ℕ} {i j} (h : Apart s i j) : Apart s j i := by
  obtain ⟨hi,hj,hij,h1,h2⟩ := h
  exact ⟨hj,hi,Ne.symm hij,h2,h1⟩

theorem cut_unique {s t : Finset ℕ} {i j a b : ℕ} (h : Apart s i j)
    (k : Apart t a b) (h1 : cut s i = cut t a) (h2 : cut s j = cut t b) :
    s = t ∧ i = a ∧ j = b := by
  have ha := cut_unique_aux h k h1 h2
  have hb := cut_unique_aux h.symm k.symm h2 h1
  refine ⟨?_, ha,hb⟩
  subst a
  have e := cut_step h.1
  rw [h1,cut_step k.1] at e
  exact Finset.val_inj.mp (add_right_cancel e.symm)

theorem old_in_rest {s : Finset ℕ} {n i j : ℕ} (hs : Minimal n s)
    (h : Apart s i j) : old i ⊆ ((s.erase i).erase j).val := by
  intro k hk
  have hkm := closed_below hs h.1 hk
  have hkj := h.2.2.2.2
  have hk2 : k+2 = i := by
    unfold old at hk
    split_ifs at hk <;> simp at hk
    omega
  exact Finset.mem_erase.mpr ⟨by omega,Finset.mem_erase.mpr ⟨by omega,hkm⟩⟩

/-- Conversely, each ordered pair of nonconsecutive tips of a cheapest union
    gives precisely one oriented exceptional edge. -/
theorem exception_of_union {s : Finset ℕ} {n i j : ℕ} (hs : Minimal n s)
    (h : Apart s i j) : exceptional (cut s i) (cut s j) := by
  let d := (s.erase i).erase j
  have h1 : d.val + {j} = (s.erase i).val :=
    cut_eq (Finset.mem_erase.mpr ⟨Ne.symm h.2.2.1,h.2.1⟩)
  have h2 : d.val + {i} = (s.erase j).val := by
    unfold d
    rw [Finset.erase_right_comm]
    exact cut_eq (Finset.mem_erase.mpr ⟨h.2.2.1,h.1⟩)
  have h3 : old i + old j ⊆ d.val := by
    intro k hk
    rcases mem_add.mp hk with hk|hk
    · exact old_in_rest hs h hk
    · unfold d
      rw [Finset.erase_right_comm]
      exact old_in_rest hs h.symm hk
  let z := d.val + (old i + old j)
  refine ⟨cut_ne h,z,⟨j,?_⟩,⟨i,?_⟩,?_⟩
  · unfold z cut
    rw [← h1]
    ac_rfl
  · unfold z cut
    rw [← h2]
    ac_rfl
  · rw [← card_core z, ← card_core (cut s i), cut_core hs h.1, ← h1, card_add, card_singleton]
    have hz : core z = d.val := (parts_unique d.nodup h3).1
    rw [hz]

end Stairs

