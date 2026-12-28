import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
Reference statement for the diameter question. This file imports only Mathlib.
Each unordered edge occurs once. The top adjacency eigenvalue is at index
zero in Mathlib's nonincreasing list with multiplicities.
-/
namespace DiameterQuestion
open SimpleGraph Real Finset
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def contribution : Sym2 V → ℝ :=
  Sym2.lift ⟨fun u v ↦ 1/√((G.degree u:ℝ) * G.degree v),fun u v ↦ by dsimp; rw [mul_comm]⟩

def index : ℝ := ∑ e ∈ G.edgeFinset, contribution G e

variable [Nontrivial V]

def rho : ℝ := (G.isHermitian_adjMatrix ℝ).eigenvalues₀ ⟨0,Fintype.card_pos⟩

def Statement : Prop :=
  G.Connected → 0 < rho G ∧ (G.diam:ℝ) + Real.log (rho G) < 2 * index G

end

def Goal : Prop :=
  ∀ {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    [DecidableRel H.Adj] [Nontrivial W], Statement H

end DiameterQuestion
