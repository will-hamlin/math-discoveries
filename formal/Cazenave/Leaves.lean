import Cazenave.Graph

/-!
# Deleting a leaf

Only the weights of the old neighbor and of the new vertex change.
-/

namespace RandicGap
open Finset Real
open scoped Classical
noncomputable section

variable {V : Type*} {G : SimpleGraph V} {S : Finset V} {a v : V}

theorem leaf_info (leaf : nbr G S a = {v}) : v ∈ S ∧ G.Adj a v :=
  mem_nbr.mp (leaf.symm ▸ mem_singleton_self v : v ∈ nbr G S a)

theorem leaf_only (leaf : nbr G S a = {v}) {u : V} (hu : u ∈ S) (hadj : G.Adj a u) :
    u = v := by
  have ht := mem_nbr.mpr ⟨hu, hadj⟩
  rw [leaf, mem_singleton] at ht
  exact ht

theorem linked_erase_leaf (ha : a ∉ S) (leaf : nbr G S a = {v})
    (hc : Linked G (insert a S)) : Linked G S := by
  intro T hT hne hproper
  have ht : T ⊆ insert a S := fun _ hx => mem_insert_of_mem (hT hx)
  by_cases hv : v ∈ T
  · have hne' : insert a T ≠ insert a S := by
      intro he
      apply hproper
      refine Subset.antisymm hT fun x hx => ?_
      have hxa : x ≠ a := fun e => ha (e ▸ hx)
      have hi : x ∈ insert a T := he.symm ▸ mem_insert_of_mem hx
      exact (mem_insert.mp hi).resolve_left hxa
    obtain ⟨x, hx, y, hy, hout, hadj⟩ := hc (insert a T)
      (insert_subset_iff.mpr ⟨mem_insert_self .., ht⟩) (insert_nonempty ..) hne'
    rw [mem_insert, not_or] at hout
    have hy' := (mem_insert.mp hy).resolve_left hout.1
    rcases mem_insert.mp hx with rfl | hx'
    · exact False.elim (hout.2 ((leaf_only leaf hy' hadj).symm ▸ hv))
    · exact ⟨x, hx', y, hy', hout.2, hadj⟩
  · have hne' : T ≠ insert a S := by
      intro he
      exact ha (hT (he.symm ▸ mem_insert_self ..))
    obtain ⟨x, hx, y, hy, hout, hadj⟩ := hc T ht hne hne'
    rcases mem_insert.mp hy with rfl | hy'
    · exact False.elim (hv (leaf_only leaf (hT hx) hadj.symm ▸ hx))
    · exact ⟨x, hx, y, hy', hout, hadj⟩

def deficit (G : SimpleGraph V) (S : Finset V) (v : V) :=
  ∑ u ∈ nbr G S v, (1 - weight G S u)

theorem leaf_scalar {d z : ℝ} (_hd : 1 < d) :
    1 / √d + (1 / √d - 1 / √(d-1)) * z = F d + J d * (d-1-z) := by
  have h₀ : d * (1 / √d) = √d := by rw [← mul_div_assoc, mul_one, Real.div_sqrt]
  have h₁ : (d-1) * (1 / √(d-1)) = √(d-1) := by
    rw [← mul_div_assoc, mul_one, Real.div_sqrt]
  unfold F J
  linarith only [h₀, h₁]

theorem leaf_formula (ha : a ∉ S) (leaf : nbr G S a = {v})
    (hd : 1 < deg G S v + 1) :
    randic G (insert a S) - randic G S =
      F (deg G S v + 1) + J (deg G S v + 1) * deficit G S v := by
  have ⟨hv, hav⟩ := leaf_info leaf
  have heq : ∀ u ∈ S, u ≠ v → weight G (insert a S) u = weight G S u := by
    intro u hu hne
    have hna : ¬ G.Adj u a := fun h => hne (leaf_only leaf hu h.symm)
    simp only [weight, deg, nbr, filter_insert, if_neg hna]
  have ha' : a ∉ nbr G S v := fun h => ha (nbr_sub G S v h)
  have hv' : weight G (insert a S) v = 1 / √(deg G S v + 1) := by
    have he : nbr G (insert a S) v = insert a (nbr G S v) := by
      rw [nbr, nbr, filter_insert, if_pos hav.symm]
    rw [weight, deg, he, card_insert_of_notMem ha', Nat.cast_add, Nat.cast_one, deg]
  have hwa : weight G (insert a S) a = 1 := by
    have he : nbr G (insert a S) a = {v} := by
      rw [nbr, filter_insert, if_neg G.irrefl]
      exact leaf
    simp [weight, deg, he]
  have hrow : row G S (weight G (insert a S)) a = weight G (insert a S) v := by
    rw [row, leaf, sum_singleton]
  have hdef : deficit G S v = deg G S v + 1 - 1 - row G S (weight G S) v := by
    simp [deficit, sum_sub_distrib, deg, row]
  have hchange := form_change_both (G := G) hv heq
  rw [hv', weight] at hchange
  rw [randic, randic, form_insert ha, hrow, hwa, hv', hdef, ← leaf_scalar hd, add_sub_cancel_right]
  linarith

end
end RandicGap
