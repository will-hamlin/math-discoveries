import Cazenave.RankBoundsQuestion

/-! A partition description of the equality cases.
In a complete multipartite graph, the parts are the fibers of the
open neighborhood map. Equal degrees then mean equal part sizes. -/
namespace RankBounds
open SimpleGraph DiameterQuestion Finset
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def parts := univ.image (fun v => G.neighborFinset v)

def CompleteParts : Prop :=
  ∀ i j, G.Adj i j ↔ G.neighborFinset i ≠ G.neighborFinset j

def EqualDegrees : Prop := ∀ i j, G.degree i = G.degree j

def LapEquality : Prop :=
  ∀ {W : Type} [Fintype W] [DecidableEq W] [Nontrivial W]
    (H : SimpleGraph W) [DecidableRel H.Adj], H.Connected →
    (index H = (((H.adjMatrix ℝ).rank / 2 : ℕ) : ℝ) * mu H / 2 ↔
      CompleteParts H ∧ EqualDegrees H ∧ ((parts H).card = 2 ∨ (parts H).card = 3))

def AdjEquality : Prop :=
  ∀ {W : Type} [Fintype W] [DecidableEq W] [Nontrivial W]
    (H : SimpleGraph W) [DecidableRel H.Adj], H.Connected →
    (index H = (((H.adjMatrix ℝ).rank / 2 : ℕ) : ℝ) * rho H ↔
      CompleteParts H ∧ (parts H).card = 2)

def QuadraticEquality : Prop :=
  ∀ {W : Type} [Fintype W] [DecidableEq W] [Nontrivial W]
    (H : SimpleGraph W) [DecidableRel H.Adj], H.Connected →
    (index H = (((H.adjMatrix ℝ).rank:ℝ) + rho H)^2 / 8 ↔
      CompleteParts H ∧ (parts H).card = 2 ∧ H.edgeFinset.card = 4)

end
end RankBounds
