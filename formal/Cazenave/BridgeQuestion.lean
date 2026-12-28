import Cazenave.Question

/-! An infinite set of strict reversals. The vertex type may depend on k.
The Randić index is the unordered edge sum in the shared Mathlib-only reference.
The second eigenvalue is at index one, counted with multiplicity.
-/
namespace BridgeQuestion
open SimpleGraph DiameterQuestion Real
noncomputable section

def Breaks (k : ℕ) {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  Fintype.card V = 2*k ∧ G.Connected ∧ G.radius = 3 ∧ G.diam = 5 ∧
    index G - Real.log (G.radius.toNat:ℝ) <
    (G.isHermitian_adjMatrix ℝ).eigenvalues₀ ⟨1,Fintype.one_lt_card⟩

def Goal : Prop :=
  ∀ k : ℕ, 29 ≤ k →
    ∃ (V : Type) (t : Fintype V) (e : DecidableEq V) (h : Nontrivial V)
      (G : SimpleGraph V) (a : DecidableRel G.Adj), @Breaks k V t e h G a

end
end BridgeQuestion
