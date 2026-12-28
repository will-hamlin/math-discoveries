import Shapes
import Corners

namespace Stairs
open Finset
open scoped Classical

/-- The oriented pairs of corners, omitting equal and consecutive ones. -/
noncomputable def pairs (s : Finset ℕ) :=
  (s ×ˢ s).filter (fun p => Apart s p.1 p.2)

theorem mem_pairs {s : Finset ℕ} {i j : ℕ} : (i,j) ∈ pairs s ↔ Apart s i j := by
  simp only [pairs, mem_filter,mem_product]
  exact ⟨fun h => h.2, fun h => ⟨⟨h.1,h.2.1⟩, h⟩⟩

theorem below2 {n : ℕ} {s : Finset ℕ} (hs : Minimal n s) {i : ℕ} (hi : i ∈ s)
    (h2 : 2 ≤ i) : i - 2 ∈ s := by
  exact closed_below hs hi (by simp [old, not_lt.mpr h2])

theorem pairs_count {n : ℕ} {s : Finset ℕ} (hs : Minimal n s) (hn : 2 ≤ n) :
    (pairs s).card + (n + (n-2) + (n-2)) = n*n := by
  let t := s \ range 2
  let diag := s.image (fun i => (i,i))
  let fwd := t.image (fun i => (i,i-2))
  let rev := t.image (fun i => (i-2,i))
  have hd : diag.card = n := by
    unfold diag
    rw [card_image_of_injOn (by intro i _ j _ e; exact congrArg Prod.fst e),hs.1]
  have ht : t.card = n-2 := by
    rw [show t = s \ range 2 from rfl,card_sdiff_of_subset (first_two hs hn),hs.1,card_range]
  have hf : fwd.card = n-2 := by
    unfold fwd
    rw [card_image_of_injOn (by intro i _ j _ e; exact congrArg Prod.fst e),ht]
  have hr : rev.card = n-2 := by
    unfold rev
    rw [card_image_of_injOn (by intro i _ j _ e; exact congrArg Prod.snd e),ht]
  have md (i j : ℕ) : (i,j) ∈ diag ↔ i ∈ s ∧ i = j := by simp [diag]; grind
  have mf (i j : ℕ) : (i,j) ∈ fwd ↔ i ∈ s ∧ j+2 = i := by
    simp [fwd,t]
    grind
  have mr (i j : ℕ) : (i,j) ∈ rev ↔ j ∈ s ∧ i+2 = j := by
    simp [rev,t]
    grind
  have d1 : Disjoint diag fwd := by
    rw [disjoint_left]
    rintro ⟨i,j⟩ h1 h2
    rw [md] at h1
    rw [mf] at h2
    grind
  have d2 : Disjoint (diag ∪ fwd) rev := by
    rw [disjoint_left]
    rintro ⟨i,j⟩ h1 h2
    rw [mem_union,md,mf] at h1
    rw [mr] at h2
    grind
  have d3 : Disjoint (pairs s) (diag ∪ fwd ∪ rev) := by
    rw [disjoint_left]
    rintro ⟨i,j⟩ h1 h2
    rw [mem_pairs,Apart] at h1
    rw [mem_union,mem_union,md,mf,mr] at h2
    grind
  have eq : pairs s ∪ (diag ∪ fwd ∪ rev) = s ×ˢ s := by
    ext ⟨i,j⟩
    rw [mem_union,mem_pairs,Apart,mem_union,mem_union,md,mf,mr,mem_product]
    have a : i ∈ s → j+2 = i → j ∈ s := by
      rintro hi rfl
      simpa using (below2 hs hi (by omega))
    have b : j ∈ s → i+2 = j → i ∈ s := by
      rintro hj rfl
      simpa using (below2 hs hj (by omega))
    grind
  have hc := congrArg Finset.card eq
  rw [card_union_of_disjoint d3,card_union_of_disjoint d2,card_union_of_disjoint d1,
    hd,hf,hr,card_product,hs.1] at hc
  exact hc

end Stairs

