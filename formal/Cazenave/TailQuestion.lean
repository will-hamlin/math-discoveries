import Cazenave.Question

/-! The fixed-radius problem in the original graph quantities, independent
of any construction, partition or choice of test vector. -/
namespace TailQuestion
open SimpleGraph DiameterQuestion
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] (G : SimpleGraph V)
  [DecidableRel G.Adj]

def gap : ℝ := 2 * index G - rho G

def Lower : Prop :=
  ∀ {W : Type*} [Fintype W] [DecidableEq W] [Nontrivial W] (H : SimpleGraph W)
    [DecidableRel H.Adj], H.Connected →
      1 ≤ gap H ∧ (gap H = 1 ↔ H = ⊤)

def Approximation : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∀ ε : ℝ, 0 < ε →
    ∃ (W : Type) (t : Fintype W) (e : DecidableEq W) (h : Nontrivial W)
      (H : SimpleGraph W) (a : DecidableRel H.Adj),
      H.Connected ∧ H.radius = r ∧ H.diam = 2*r-1 ∧ @gap W t e h H a < 1 + ε

def Reversals : Prop :=
  ∀ q : ℕ, 82 ≤ q →
    ∃ (W : Type) (t : Fintype W) (e : DecidableEq W) (h : Nontrivial W)
      (H : SimpleGraph W) (a : DecidableRel H.Adj),
      @Fintype.card W t = q^4+4 ∧ H.Connected ∧ H.radius = 3 ∧ H.diam = 5 ∧
        @gap W t e h H a < Real.log (H.radius.toNat:ℝ)

def Goal.{u} : Prop := Lower.{u} ∧ Approximation ∧ Reversals

end
end TailQuestion
