import Cazenave.Graph

/-!
# A lower bound from endpoint degree ratios

Apply a symmetric inequality to each edge and sum the two endpoint charges.
This proves the starting bound without any spectral hypotheses.
-/

namespace RandicGap
open Finset Real
open scoped Classical
noncomputable section

theorem edge_charge {a s x y : ℝ} (ha : 0 < a) (hax : a ≤ x) (hay : a ≤ y)
    (hxs : x ≤ s) (hys : y ≤ s) :
    √(a*s) / (a+s) * (1/x + 1/y) ≤ 1/√x * (1/√y) := by
  have hx := ha.trans_le hax
  have hy := ha.trans_le hay
  have hs := hx.trans_le hxs
  have h1 : a*x ≤ s*y := by rw [mul_comm a]; gcongr
  have h2 : a*y ≤ s*x := by rw [mul_comm a]; gcongr
  have hbase : √(a*s) * (x+y) ≤ (a+s) * (√x * √y) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
      Real.sq_sqrt hx.le, Real.sq_sqrt hy.le]
    nlinarith only [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]
  have hrec {u : ℝ} (hu : 0 < u) : 1/√u = √u/u := by
    field_simp
    nlinarith [Real.sq_sqrt hu.le]
  rw [hrec hx, hrec hy]
  field_simp
  linarith

variable {V : Type*} {G : SimpleGraph V} {S : Finset V}

theorem degree_lower {a s : ℝ} (ha : 0 < a)
    (hl : ∀ v ∈ S, a ≤ deg G S v) (hu : ∀ v ∈ S, deg G S v ≤ s) :
    √(a*s) / (a+s) * S.card ≤ randic G S := by
  let c : ℝ := √(a*s) / (a+s)
  let f : V → ℝ := fun u => 1 / deg G S u
  let one : V → ℝ := fun _ => 1
  have hform : c * (form G S f one + form G S one f) ≤
      form G S (weight G S) (weight G S) := by
    unfold form
    rw [← sum_add_distrib, mul_sum]
    refine sum_le_sum fun v hv => ?_
    unfold row
    rw [mul_sum, mul_sum, ← sum_add_distrib, mul_sum, mul_sum]
    refine sum_le_sum fun u hU => ?_
    have hu' := nbr_sub G S v hU
    change c * ((1 / deg G S v) * 1 + 1 * (1 / deg G S u)) ≤ _
    rw [mul_one, one_mul]
    exact edge_charge ha (hl _ hv) (hl _ hu') (hu _ hv) (hu _ hu')
  have hmass : form G S f one = S.card := by
    have h1 : (∑ _ ∈ S, (1:ℝ)) = S.card := by simp
    rw [← h1, form]
    refine sum_congr rfl fun v hv => ?_
    have hp := ha.trans_le (hl v hv)
    have hrow : row G S one v = deg G S v := by simp [row, deg, one]
    rw [hrow]
    change 1 / deg G S v * deg G S v = 1
    exact one_div_mul_cancel hp.ne'
  rw [form_symm G S one f, hmass] at hform
  unfold randic
  dsimp [c] at hform
  linarith

theorem baseline (hn : 2 ≤ S.card) (hc : Linked G S) :
    √((S.card : ℝ) - 1) ≤ randic G S := by
  have hs : (2 : ℝ) ≤ S.card := by exact_mod_cast hn
  have ht := degree_lower (G := G) (S := S) (show (0:ℝ) < 1 by norm_num)
    (fun _ hv => deg_one_le hc hn hv) (fun _ hv => deg_le hv)
  rw [one_mul, add_sub_cancel, div_mul_cancel₀ _ (by linarith : (S.card : ℝ) ≠ 0)] at ht
  exact ht

theorem no_leaves (hn : 3 ≤ S.card) (hd : ∀ v ∈ S, 2 ≤ deg G S v) :
    h ((S.card : ℝ) - 1) ≤ randic G S := by
  have hs : (2 : ℝ) ≤ (S.card : ℝ) - 1 := by
    rw [le_sub_iff_add_le]
    norm_num
    exact_mod_cast hn
  apply (core_lower hs).trans
  apply le_trans _ (degree_lower (by norm_num) hd (fun _ hv => deg_le hv))
  have hroot : 2 * √(2 * ((S.card : ℝ) - 1)) ≤ 2 + ((S.card : ℝ) - 1) := by
    apply le_of_sq_le_sq _ (by linarith)
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    nlinarith [sq_nonneg ((S.card : ℝ) - 3)]
  have hp : 0 < 2 + ((S.card : ℝ) - 1) := by linarith
  field_simp
  linarith

end
end RandicGap
