import Cazenave.GlobalGap
import Cazenave.TailMetric
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! At any fixed radius the infimum is one. The first explicit family
at radius three has q^4 + 4 vertices and a strict reversal for all q ≥ 82. -/
namespace CliqueTails
open SimpleGraph Real TailQuestion
open scoped Classical
noncomputable section

theorem approximate : Approximation := by
  intro r hr ε hε
  by_cases he : r = 1
  · subst r
    let H : SimpleGraph Bool := ⊤
    let a : DecidableRel H.Adj := Classical.decRel _
    have hc : H.Connected := connected_top
    refine ⟨Bool,inferInstance,inferInstance,inferInstance,H,a,hc,?_,?_,?_⟩
    · simp [H,radius_top]
    · simp [H,diam_top]
    · rw [(sharp hc).2.mpr (show H=⊤ by rfl)]
      linarith
  let m := r-2
  have hm : r = m+2 := by omega
  obtain ⟨q,hq⟩ := exists_nat_gt (max 1 (4*(m+1:ℝ)/ε))
  obtain ⟨h1,h2⟩ := max_lt_iff.mp hq
  have h : 2 ≤ q := by exact_mod_cast (show 1 < q by exact_mod_cast h1)
  let _ := nontrivial h m
  obtain ⟨hc,hR,hD⟩ := distances h m
  refine ⟨Point q m,inferInstance,inferInstance,inferInstance,tails q m,inferInstance,hc,
    by rw [hR,← hm],by omega,?_⟩
  refine (small_gap h m).trans_lt (add_lt_add_right ?_ _)
  rw [div_lt_iff₀ (by linarith : (0:ℝ)<q),mul_comm ε]
  exact (div_lt_iff₀ hε).mp h2

theorem explicit : Reversals := by
  intro q hq
  have h : 2 ≤ q := by omega
  let _ := nontrivial h 1
  obtain ⟨hc,hR,hD⟩ := distances h 1
  have hr : (tails q 1).radius = 3 := by norm_num at hR; exact hR
  refine ⟨Point q 1,inferInstance,inferInstance,inferInstance,tails q 1,inferInstance,
    order_three h,hc,hr,hD,?_⟩
  rw [hr,ENat.toNat_ofNat]
  refine (small_gap h 1).trans_lt ?_
  have hh : (82:ℝ) ≤ q := by exact_mod_cast hq
  have h8 : 8 / (q:ℝ) ≤ 8 / 82 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hh
  norm_num
  linarith only [h8,Real.log_three_gt_d9]

theorem answered.{u} : Goal.{u} := ⟨all_lower,approximate,explicit⟩

#print axioms approximate
#print axioms explicit
#print axioms answered
end
end CliqueTails
