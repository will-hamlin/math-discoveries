import Cazenave.RankBoundsQuestion

/-! Exact optimality statements for connected nontrivial finite simple graphs.
Integer division rounds q/2 down before conversion to a real number. -/
namespace RankBounds
open SimpleGraph DiameterQuestion
noncomputable section

/-- Reducing either coefficient permits arbitrarily large additive errors.
One graph of the prescribed rank witnesses both errors simultaneously. -/
def SharpAtEachRank : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∀ a b : ℝ, a < ((q / 2 : ℕ) : ℝ) / 2 →
    b < ((q / 2 : ℕ) : ℝ) → ∀ M : ℝ,
      ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Nontrivial V)
        (G : SimpleGraph V) (_ : DecidableRel G.Adj), G.Connected ∧
        (G.adjMatrix ℝ).rank = q ∧ M < index G - a * mu G ∧ M < index G - b * rho G

def BoundedGap (q : ℕ) : Prop :=
  ∃ M : ℝ, ∀ {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj], G.Connected →
      (G.adjMatrix ℝ).rank = q → index G - mu G ≤ M

/-- A rank-only additive term works exactly for ranks at most five. -/
def GapThreshold : Prop := ∀ q : ℕ, BoundedGap q ↔ q ≤ 5

/-- Every smaller constant fails at every sufficiently large rank. -/
def SharpQuadratic : Prop :=
  ∀ c : ℝ, c < 1/8 → ∃ N : ℕ, ∀ q : ℕ, N ≤ q →
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Nontrivial V)
      (G : SimpleGraph V) (_ : DecidableRel G.Adj), G.Connected ∧
      (G.adjMatrix ℝ).rank = q ∧ c * ((q:ℝ) + rho G)^2 < index G

end
end RankBounds
