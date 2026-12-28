import Cazenave.Question
import Cazenave.Spectral
import Cazenave.EdgeSum

/-!
Relate the two independent definitions in Question to the quantities used
in the proof. The edge-counting translation is shared with the rank problem.
-/
namespace DiameterGap
open SimpleGraph Real Finset DiameterQuestion RandicGap
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

variable [Nontrivial V]

theorem rho_eq_largest : rho G = largest G := by
  let A := G.isHermitian_adjMatrix ℝ
  let z : Fin (Fintype.card V) := ⟨0,Fintype.card_pos⟩
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin _)
  apply le_antisymm
  · have h := le_sup' A.eigenvalues (mem_univ (e z))
    change A.eigenvalues₀ (e.symm (e z)) ≤ largest G at h
    rwa [e.symm_apply_apply] at h
  · apply sup'_le
    intro i _
    exact A.eigenvalues₀_antitone (show z ≤ e.symm i from Nat.zero_le _)

theorem answered : DiameterQuestion.Statement G := by
  intro h
  rw [rho_eq_largest,index_eq_randic]
  exact ⟨largest_pos G h,diameter_spectral G h⟩

#print axioms rho_eq_largest
#print axioms answered
end
end DiameterGap
