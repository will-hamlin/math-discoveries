import Cazenave.Answer

/-! The diameter bound with the maximum degree in place of the largest eigenvalue. -/
namespace DiameterGap
open SimpleGraph DiameterQuestion

variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] (G : SimpleGraph V)
  [DecidableRel G.Adj]

theorem degree_answered (h : G.Connected) :
    Real.log (rho G) ≤ Real.log (G.maxDegree:ℝ) ∧
      (G.diam:ℝ) + Real.log (G.maxDegree:ℝ) < 2 * index G := by
  have hp := largest_pos G h
  rw [rho_eq_largest,index_eq_randic]
  exact ⟨Real.log_le_log hp (largest_le G),
    diameter_log G h (hp.trans_le (largest_le G)) le_rfl⟩

end DiameterGap
