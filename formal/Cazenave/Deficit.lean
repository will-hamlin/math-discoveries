import Cazenave.Leaves

/-!
# The mandatory loss at neighbors of a surviving nonstar
-/

namespace RandicGap
open Finset Real
open scoped Classical
noncomputable section

variable {V : Type*} {G : SimpleGraph V} {S : Finset V} {v : V}

theorem deficit_one {u : V} (hu : 2 ≤ deg G S u) :
    b ≤ 1 - weight G S u := by
  unfold b weight
  exact sub_le_sub_left (one_div_le_one_div_of_le (by positivity) (Real.sqrt_le_sqrt hu)) _

theorem deficit_lower (hc : Linked G S) (hn : 2 ≤ S.card)
    {T : Finset V} (hT : T ⊆ nbr G S v) :
    ∑ u ∈ T, (1 - weight G S u) ≤ deficit G S v := by
  apply sum_le_sum_of_subset_of_nonneg hT
  intro u hu _
  have h1 := deg_one_le hc hn (nbr_sub G S v hu)
  have h2 := one_div_le_one_div_of_le (by positivity : (0:ℝ) < √1) (Real.sqrt_le_sqrt h1)
  simp only [Real.sqrt_one, div_one] at h2
  exact sub_nonneg.mpr h2

theorem deficit_split (hc : Linked G S) (hn : 2 ≤ S.card)
    (hnon : Nonstar G S) (hv : v ∈ S) :
    (deg G S v + 1 = S.card ∧ 2 * b ≤ deficit G S v) ∨
    (deg G S v + 1 ≤ (S.card : ℝ) - 1 ∧ b ≤ deficit G S v) := by
  have hmiss : v ∉ nbr G S v := fun h => G.irrefl (mem_nbr.mp h).2
  have hsub : insert v (nbr G S v) ⊆ S := insert_subset_iff.mpr ⟨hv, nbr_sub G S v⟩
  by_cases hall : insert v (nbr G S v) = S
  · left
    have hcard := congrArg Finset.card hall
    rw [card_insert_of_notMem hmiss] at hcard
    refine ⟨by unfold deg; exact_mod_cast hcard, ?_⟩
    obtain ⟨x, hx, y, hy, hxv, hyv, hxy⟩ := hnon v hv
    have hm : ∀ u ∈ S, u ≠ v → u ∈ nbr G S v := by
      intro u hu hne
      rw [← hall] at hu
      exact (mem_insert.mp hu).resolve_left hne
    have hx' := hm x hx hxv
    have hy' := hm y hy hyv
    have hd₁ : 2 ≤ deg G S x :=
      deg_two_le (mem_nbr.mpr ⟨hy, hxy⟩) (mem_nbr.mpr ⟨hv, (mem_nbr.mp hx').2.symm⟩) hyv
    have hd₂ : 2 ≤ deg G S y :=
      deg_two_le (mem_nbr.mpr ⟨hx, hxy.symm⟩) (mem_nbr.mpr ⟨hv, (mem_nbr.mp hy').2.symm⟩) hxv
    have hp : ({x, y} : Finset V) ⊆ nbr G S v :=
      insert_subset_iff.mpr ⟨hx', singleton_subset_iff.mpr hy'⟩
    apply le_trans _ (deficit_lower hc hn hp)
    rw [sum_pair hxy.ne]
    linarith [deficit_one hd₁, deficit_one hd₂]
  · right
    have hcard : (insert v (nbr G S v)).card < S.card :=
      card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hall⟩)
    rw [card_insert_of_notMem hmiss] at hcard
    constructor
    · rw [le_sub_iff_add_le]
      unfold deg
      exact_mod_cast (show (nbr G S v).card + 1 + 1 ≤ S.card by omega)
    obtain ⟨x, hx, y, hy, hout, hxy⟩ :=
      hc _ hsub (insert_nonempty v _) hall
    rw [mem_insert, not_or] at hout
    rcases mem_insert.mp hx with hxv | hx'
    · subst x
      exact False.elim (hout.2 (mem_nbr.mpr ⟨hy, hxy⟩))
    · have hd : 2 ≤ deg G S x :=
        deg_two_le (mem_nbr.mpr ⟨hy, hxy⟩) (mem_nbr.mpr ⟨hv, (mem_nbr.mp hx').2.symm⟩) hout.1
      apply le_trans _ (deficit_lower hc hn (singleton_subset_iff.mpr hx'))
      rw [sum_singleton]
      exact deficit_one hd

theorem leaf_nonstar (ha : a ∉ S) (leaf : nbr G S a = {v}) (hn : 2 ≤ S.card)
    (hc : Linked G S) (hnon : Nonstar G S)
    (ih : h ((S.card : ℝ) - 1) ≤ randic G S) :
    h (S.card : ℝ) ≤ randic G (insert a S) := by
  have hv := (leaf_info leaf).1
  have hd : 1 < deg G S v + 1 := by linarith [deg_one_le hc hn hv]
  have hstep := add_leaf hd (deficit_split hc hn hnon hv)
  rw [← leaf_formula ha leaf hd] at hstep
  linarith

end
end RandicGap
