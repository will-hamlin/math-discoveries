import Cazenave.Question

/-! The original radius inequality, with a strict strengthening by the maximum degree.
The same independent edge sum and largest adjacency eigenvalue are used as for diameter. -/
namespace RadiusQuestion
open SimpleGraph DiameterQuestion
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
  (G : SimpleGraph V) [DecidableRel G.Adj]

def Statement : Prop :=
  G.Connected → 0 < rho G ∧
    (G.radius.toNat:ℝ) + Real.log (rho G) ≤
      (G.radius.toNat:ℝ) + Real.log (G.maxDegree:ℝ) ∧
    (G.radius.toNat:ℝ) + Real.log (G.maxDegree:ℝ) < 1 + index G

def Goal : Prop :=
  ∀ {W : Type*} [Fintype W] [DecidableEq W] [Nontrivial W]
    (H : SimpleGraph W) [DecidableRel H.Adj], Statement H

end
end RadiusQuestion
