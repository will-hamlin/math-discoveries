import Cazenave.Star
import Cazenave.Deficit

/-!
# A gap in the Randić index for all connected nonstars

The first theorem has only graph hypotheses. The second also assumes the
edge and spectral trace inequalities, with the edge count given by half
the sum of degrees. No spectral theorem is postulated as an axiom.
-/

namespace RandicGap
open Finset Real
open scoped Classical
noncomputable section

variable {V : Type*} {G : SimpleGraph V} {S : Finset V}

theorem sharp_nonstar (hn : 3 ≤ S.card) (hc : Linked G S) (hnon : Nonstar G S) :
    h ((S.card : ℝ) - 1) ≤ randic G S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hleaf : ∃ a ∈ S, (nbr G S a).card = 1
    · obtain ⟨a, ha, hcard⟩ := hleaf
      obtain ⟨v, hv⟩ := card_eq_one.mp hcard
      have hne : a ∉ S.erase a := notMem_erase a _
      have hr : insert a (S.erase a) = S := insert_erase ha
      have hnb : nbr G (S.erase a) a = {v} := by
        have he : nbr G (S.erase a) a = nbr G (insert a (S.erase a)) a := by
          rw [nbr, nbr, filter_insert, if_neg G.irrefl]
        rw [he, hr, hv]
      have hnon' : Nonstar G (insert a (S.erase a)) := hr.symm ▸ hnon
      have hc' : Linked G (S.erase a) :=
        linked_erase_leaf hne hnb (by rw [hr]; exact hc)
      have hbound : h ((S.erase a).card : ℝ) ≤ randic G (insert a (S.erase a)) := by
        by_cases hs : Nonstar G (S.erase a)
        · have hn' := leaf_size hnon' hnb
          exact leaf_nonstar hne hnb (by omega) hc' hs (ih _ (erase_ssubset ha) hn' hc' hs)
        · exact leaf_star hne hnb hc' hs hnon'
      rw [hr, card_erase_of_mem ha, Nat.cast_sub (by omega), Nat.cast_one] at hbound
      exact hbound
    · apply no_leaves hn
      intro v hv
      have hpos := card_pos.mpr (has_neighbor hc (by omega) hv)
      have hne : (nbr G S v).card ≠ 1 := fun he => hleaf ⟨v, hv, he⟩
      unfold deg
      exact_mod_cast (show 2 ≤ (nbr G S v).card by omega)

theorem squared_of_trace {ρ t : ℝ} (hn : 6 ≤ S.card)
    (hc : Linked G S) (hnon : Nonstar G S)
    (hedge : volume G S / 2 ≤ ρ * randic G S)
    (htrace : ρ^2 + (max t 0)^2 + ((S.card : ℝ) - 1) ≤ volume G S) :
    (S.card : ℝ) - 1 + t < (randic G S)^2 := by
  have hs : (5:ℝ) ≤ (S.card : ℝ) - 1 := by
    rw [le_sub_iff_add_le]
    norm_num
    exact_mod_cast hn
  apply strict_large hs hedge _ (sharp_nonstar (by omega) hc hnon)
  linarith

#print axioms sharp_nonstar
#print axioms squared_of_trace

end
end RandicGap
