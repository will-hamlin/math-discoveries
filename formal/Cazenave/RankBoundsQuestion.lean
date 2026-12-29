import Cazenave.Question
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The four bounds are from the Duhamel–Cazenave archive. Each witness
must be a connected simple graph. We use ordinary real matrix rank, the
top eigenvalues in descending order, and the unordered edge definition of R. -/
namespace RankBounds
open SimpleGraph DiameterQuestion
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
  (G : SimpleGraph V) [DecidableRel G.Adj]

def mu : ℝ :=
  (G.isHermitian_lapMatrix ℝ).eigenvalues₀ ⟨0,Fintype.card_pos⟩

def FirstPair : Prop :=
  G.Connected ∧ Fintype.card V = 602 ∧
  ((G.adjMatrix ℝ).rank : ℝ)^2 + mu G < index G ∧
  (2:ℝ)^(G.adjMatrix ℝ).rank + mu G < index G

def SecondPair : Prop :=
  G.Connected ∧
  (((G.adjMatrix ℝ).rank : ℝ) + rho G) ^ Real.sqrt 2 < index G ∧
  (G.diam : ℝ) * (((G.adjMatrix ℝ).rank : ℝ) + rho G) < index G

def Goal : Prop :=
  (∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Nontrivial W)
    (H : SimpleGraph W) (_ : DecidableRel H.Adj), FirstPair H) ∧
  (∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Nontrivial W)
    (H : SimpleGraph W) (_ : DecidableRel H.Adj), SecondPair H)

end
end RankBounds
