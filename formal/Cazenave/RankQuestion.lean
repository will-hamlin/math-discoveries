import Cazenave.Question

/-! The square gap question in terms of the ordinary Laplacian and unordered edges.
The shared reference definition of the index in Question imports only Mathlib.
-/
namespace RankQuestion
open SimpleGraph DiameterQuestion
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
  [DecidableRel G.Adj] [Nontrivial V]

def star : Prop :=
  ∃ z, ∀ u v, G.Adj u v ↔ u ≠ v ∧ (u = z ∨ v = z)

def lhs : ℝ := ((G.lapMatrix ℝ).rank:ℝ) +
  (G.isHermitian_adjMatrix ℝ).eigenvalues₀ ⟨1,Fintype.one_lt_card⟩

def Statement : Prop :=
  G.Connected → lhs G ≤ (index G)^2 ∧
    (lhs G = (index G)^2 ↔ 3 ≤ Fintype.card V ∧ star G)

end

def LargeGoal : Prop :=
  ∀ {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    [DecidableRel H.Adj] [Nontrivial W], 7 ≤ Fintype.card W → Statement H

def Goal : Prop :=
  ∀ {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    [DecidableRel H.Adj] [Nontrivial W], Statement H

end RankQuestion
