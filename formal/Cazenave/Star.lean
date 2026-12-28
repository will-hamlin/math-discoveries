import Cazenave.Core
import Cazenave.Leaves

/-!
# The step from a star to a nonstar
-/

namespace RandicGap
open Finset Real
open scoped Classical
noncomputable section

theorem star_scalar {s : ℝ} (hs : s = 3 ∨ 4 ≤ s) :
    h s ≤ √(s-1) + 1/√2 - b / √(s-1) := by
  have h2 : 0 < √(2:ℝ) := by positivity
  have hx := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  rcases hs with rfl | hs
  · apply path_four.le.trans
    rw [show (3:ℝ)-1 = 2 by norm_num]
    unfold b
    field_simp
    nlinarith
  have h0 : 0 < s := by linarith
  have h1 : 0 < s-1 := by linarith
  have h17 : (17:ℝ)/10 ≤ √(s-1) := by
    rw [Real.le_sqrt (by norm_num) h1.le]
    linarith
  have hrel : (17:ℝ)/10 * √s ≤ 2 * √(s-1) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt h0.le, Real.sq_sqrt h1.le]
    linarith
  have hfrac : (7:ℝ)/10 / √(s-1) ≤ 2 / √s - 1/√(s-1) := by
    field_simp
    linarith
  have ht : √(2:ℝ) ≤ 71 / 50 := by
    rw [Real.sqrt_le_iff]
    norm_num
  have hb : 29 / 100 ≤ b := by linarith [b_spec.2.2]
  have hq := mul_le_mul hb hfrac (by positivity) b_spec.1.le
  have hd : F s ≤ 1 / (2 * √(s-1)) := by
    rw [F_eq (by linarith)]
    apply one_div_le_one_div_of_le (by positivity)
    linarith [Real.sqrt_le_sqrt (show s-1 ≤ s by linarith)]
  have hw : (1:ℝ)/2 + 1 / (2 * √(s-1)) ≤ 1 / √2 + 29/100 * (7/10 / √(s-1)) := by
    have hi : (7:ℝ)/10 ≤ 1 / √2 := by
      rw [le_div_iff₀ h2]
      linarith
    apply le_trans _ (add_le_add_left hi _)
    field_simp
    linarith
  unfold F at hd
  unfold h
  rw [← b_spec.2.2]
  simp only [div_eq_mul_inv] at hd hw hq ⊢
  linarith only [hd, hw, hq]

variable {V : Type*} {G : SimpleGraph V} {S : Finset V} {v a : V}

/-- If all edges meet c, every other vertex has just c as its neighbor. -/
theorem star_center (hc : Linked G S) (hn : 2 ≤ S.card) (hstar : ¬ Nonstar G S) :
    ∃ c ∈ S, nbr G S c = S.erase c ∧ ∀ u ∈ S, u ≠ c → nbr G S u = {c} := by
  unfold Nonstar at hstar
  push Not at hstar
  obtain ⟨c, hc', h⟩ := hstar
  have hunique : ∀ u ∈ S, u ≠ c → nbr G S u = {c} := by
    intro u hu huc
    have hsing : ∀ x ∈ nbr G S u, x = c := by
      intro x hx
      by_contra hxc
      exact h u hu x (mem_nbr.mp hx).1 huc hxc (mem_nbr.mp hx).2
    obtain ⟨x, hx⟩ := has_neighbor hc hn hu
    have hxc := hsing x hx
    refine Subset.antisymm (fun y hy => mem_singleton.mpr (hsing y hy)) ?_
    exact singleton_subset_iff.mpr (hxc ▸ hx)
  refine ⟨c, hc', Subset.antisymm (nbr_sub_erase ..) ?_, hunique⟩
  intro u hu
  obtain ⟨hne, hu'⟩ := mem_erase.mp hu
  have hadj : c ∈ nbr G S u := by rw [hunique u hu' hne]; simp
  exact mem_nbr.mpr ⟨hu', (mem_nbr.mp hadj).2.symm⟩

theorem avoids_parent (hnon : Nonstar G (insert a S)) (leaf : nbr G S a = {v}) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ v ∧ y ≠ v ∧ G.Adj x y := by
  have hv := (leaf_info leaf).1
  obtain ⟨x, hx, y, hy, hxv, hyv, hxy⟩ := hnon v (mem_insert_of_mem hv)
  rcases mem_insert.mp hx with rfl | hx'
  · rcases mem_insert.mp hy with rfl | hy'
    · exact False.elim (G.irrefl hxy)
    · exact False.elim (hyv (leaf_only leaf hy' hxy))
  rcases mem_insert.mp hy with rfl | hy'
  · exact False.elim (hxv (leaf_only leaf hx' hxy.symm))
  exact ⟨x, hx', y, hy', hxv, hyv, hxy⟩

theorem leaf_size (hnon : Nonstar G (insert a S)) (leaf : nbr G S a = {v}) :
    3 ≤ S.card := by
  have hv := (leaf_info leaf).1
  obtain ⟨x, hx, y, hy, hxv, hyv, hxy⟩ := avoids_parent hnon leaf
  have ht := one_lt_card.mpr
    ⟨x, mem_erase.mpr ⟨hxv, hx⟩, y, mem_erase.mpr ⟨hyv, hy⟩, hxy.ne⟩
  rw [card_erase_of_mem hv] at ht
  omega

theorem leaf_star (ha : a ∉ S) (leaf : nbr G S a = {v}) (hc : Linked G S)
    (hstar : ¬ Nonstar G S) (hnon : Nonstar G (insert a S)) :
    h (S.card : ℝ) ≤ randic G (insert a S) := by
  have hv := (leaf_info leaf).1
  have hsize := leaf_size hnon leaf
  have hn : 2 ≤ S.card := by omega
  obtain ⟨c, hc', hcenter, hrest⟩ := star_center hc hn hstar
  have hvc : v ≠ c := by
    intro h
    subst c
    obtain ⟨x, hx, y, hy, hxv, hyv, hxy⟩ := avoids_parent hnon leaf
    exact hyv (leaf_only (hrest x hx hxv) hy hxy)
  have hd : deg G S v = 1 := by simp [deg, hrest v hv hvc]
  have hdc : deg G S c = (S.card : ℝ) - 1 := by
    rw [deg, hcenter, card_erase_of_mem hc', Nat.cast_sub (by omega), Nat.cast_one]
  have hdef : deficit G S v = 1 - 1 / √((S.card : ℝ) - 1) := by
    rw [deficit, hrest v hv hvc, sum_singleton, weight, hdc]
  have hdiff := leaf_formula ha leaf (by linarith : 1 < deg G S v + 1)
  have hs := leaf_scalar (z := 1/√((S.card : ℝ)-1)) (by norm_num : (1:ℝ) < 1+1)
  rw [add_sub_cancel_right] at hs
  rw [hd, hdef, ← hs] at hdiff
  have he := baseline hn hc
  have hbound : (S.card : ℝ) = 3 ∨ 4 ≤ (S.card : ℝ) := by
    exact_mod_cast (show S.card = 3 ∨ 4 ≤ S.card by omega)
  apply (star_scalar hbound).trans
  norm_num at hdiff
  unfold b
  simp only [div_eq_mul_inv] at hdiff ⊢
  linarith

end
end RandicGap
