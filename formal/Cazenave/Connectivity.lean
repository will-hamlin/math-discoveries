import Cazenave.Graph
import Mathlib.Combinatorics.SimpleGraph.Diam

/-! Turn connectivity by walks into a crossing edge for each proper cut. -/
namespace RandicGap
open SimpleGraph Finset

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

theorem linked (h : G.Connected) : Linked G univ := by
  intro S _ hs hne
  by_contra h0
  have keep {u v : V} (p : G.Walk u v) (hu : u ∈ S) : v ∈ S := by
    induction p with
    | nil => exact hu
    | @cons u v w ha p ih =>
      apply ih
      by_contra hv
      exact h0 ⟨u,hu,v,mem_univ _,hv,ha⟩
  obtain ⟨u,hu⟩ := hs
  apply hne
  refine eq_univ_iff_forall.mpr fun v ↦ ?_
  obtain ⟨p⟩ := h u v
  exact keep p hu

end RandicGap
