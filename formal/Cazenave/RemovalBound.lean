import Cazenave.RemovalCharges
import Cazenave.Core

/-!
Delete any vertex z of maximum degree in a graph with no isolated vertices.
On at least seven vertices the gap pays for the square root of the remaining
degree budget, provided at least one edge survives.
-/
namespace RandicGap.Removal
open Finset Real
open scoped Classical
noncomputable section

variable {V : Type*} {G : SimpleGraph V} {S : Finset V} {z : V}

private theorem small_budget (hz : z ∉ S) (hs : 6 ≤ (S.card:ℝ))
    (hu : ∀ v ∈ insert z S, deg G (insert z S) v ≤ deg G S z)
    (h : deg G S z ≤ 3) : budget G S ≤ 2*S.card-2 := by
  by_cases he : deg G S z = 3
  · let b := fun v ↦ 2 - if G.Adj z v then (1:ℝ) else 0
    have h0 : ∀ v, 0 ≤ b v := by intro v; unfold b; split <;> norm_num
    have heq : ∑ v ∈ S, b v = 2*(S.card:ℝ)-3 := by
      unfold b
      rw [sum_sub_distrib,← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
      simpa [deg,nbr] using he
    have h1 : ∑ v ∈ active G S, (deg G S v - 1) ≤ ∑ v ∈ S, b v := by
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (show active G S ⊆ S from filter_subset _ _) (fun v _ _ ↦ h0 v))
      refine sum_le_sum fun v hv ↦ ?_
      have hb := hu v (mem_insert_of_mem (mem_active.mp hv).1)
      rw [bump hz] at hb
      unfold b
      linarith only [hb,h]
    rw [surplus,heq] at h1
    linarith
  · have h2 : deg G S z ≤ 2 := by
      unfold deg at *
      exact_mod_cast (show (nbr G S z).card ≤ 2 from by
        have h' : (nbr G S z).card ≤ 3 := by exact_mod_cast h
        have he' : (nbr G S z).card ≠ 3 := by exact_mod_cast he
        omega)
    have h1 : ∑ v ∈ active G S, (deg G S v - 1) ≤ ∑ _ ∈ active G S, (1:ℝ) := by
      refine sum_le_sum fun v hv ↦ ?_
      have hu' := hu v (mem_insert_of_mem (mem_active.mp hv).1)
      rw [bump hz] at hu'
      split at hu' <;> linarith
    rw [surplus,sum_const,nsmul_eq_mul,mul_one] at h1
    have hcard : ((active G S).card:ℝ) ≤ S.card := by
      exact_mod_cast card_le_card (show active G S ⊆ S from filter_subset _ _)
    linarith

private theorem small_degree_scalar {s R B : ℝ} (hs : 6 ≤ s) (hb : B ≤ 2*s-2)
    (hr : √3 / 4 * (s+1) ≤ R) : s + √B < R^2 := by
  have h1 : √B < s - 45/16 := by
    by_cases hp : 0 ≤ B
    · rw [Real.sqrt_lt hp (by linarith)]
      nlinarith only [hb,hs,sq_nonneg (s-6)]
    · rw [Real.sqrt_eq_zero_of_nonpos (not_le.mp hp).le]
      linarith
  have h0 : 0 ≤ √3/4 * (s+1) := by
    have hs' : 0 ≤ s := by linarith
    positivity
  have h2 := pow_le_pow_left₀ h0 hr 2
  rw [mul_pow,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤3)] at h2
  nlinarith only [h2,h1,hs,sq_nonneg (s-6)]

theorem deletion (hz : z ∉ S) (hs : 6 ≤ S.card)
    (hl : ∀ v ∈ insert z S, 1 ≤ deg G (insert z S) v)
    (hu : ∀ v ∈ insert z S, deg G (insert z S) v ≤ deg G S z)
    (hedge : 0 < volume G S) :
    (S.card:ℝ) + √(budget G S) < (randic G (insert z S))^2 := by
  have hs' : 6 ≤ (S.card:ℝ) := by exact_mod_cast hs
  by_cases h : deg G S z ≤ 3
  · have hbound := degree_lower (show (0:ℝ)<1 by norm_num) hl (fun v hv ↦ (hu v hv).trans h)
    rw [one_mul,card_insert_of_notMem hz,Nat.cast_add,Nat.cast_one] at hbound
    norm_num at hbound
    exact small_degree_scalar hs' (small_budget hz hs' hu h) hbound
  · have hm : 4 ≤ deg G S z := by
      unfold deg at *
      have h' : ¬(nbr G S z).card ≤ 3 := by exact_mod_cast h
      exact_mod_cast (show 4 ≤ (nbr G S z).card by omega)
    have he := Real.sq_sqrt (show 0 ≤ deg G S z by linarith)
    have hp : Pivot G S z (√(deg G S z)) := by
      refine ⟨hz, he.symm,?_,fun v hv ↦ hl v (mem_insert_of_mem hv),?_⟩
      · rw [Real.le_sqrt (by norm_num) (by linarith)]
        norm_num
        exact hm
      · rw [he]
        exact fun v hv ↦ hu v (mem_insert_of_mem hv)
    exact hp.removal hs' hedge

#print axioms deletion
end
end RandicGap.Removal
