import Cazenave.RankBoundsQuestion

/-! The replacement inequalities. The integer division in the first
bound takes place before casting to the reals. -/
namespace RankBounds
open SimpleGraph DiameterQuestion
noncomputable section

def Corrected : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj], G.Connected →
      index G ≤ (((G.adjMatrix ℝ).rank / 2 : ℕ) : ℝ) * mu G / 2 ∧
      index G ≤ (((G.adjMatrix ℝ).rank / 2 : ℕ) : ℝ) * rho G ∧
      index G ≤ ((G.adjMatrix ℝ).rank:ℝ) * rho G / 2 ∧
      index G ≤ (((G.adjMatrix ℝ).rank:ℝ) + rho G)^2 / 8

end
end RankBounds
