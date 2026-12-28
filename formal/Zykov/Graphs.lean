import Zykov.Main
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan

/-! Translate degrees and independence back and forth between integer
adjacency matrices and the standard mathlib graph predicates. -/

namespace Zykov
open Finset SimpleGraph
open scoped Classical

variable {V : Type*} {A : Mat V} {G : SimpleGraph V}

def asGraph (h : Mask A) : SimpleGraph V where
  Adj u v := A u v = 1
  symm := ⟨fun u v e => (h.flip v u).trans e⟩
  loopless := ⟨fun u => by simp [h.diag u]⟩

noncomputable def asMatrix (G : SimpleGraph V) : Mat V :=
  fun u v => if G.Adj u v then 1 else 0

lemma matrix_mask (G : SimpleGraph V) : Mask (asMatrix G) := by
  refine ⟨fun u v => by simp [asMatrix,adj_comm],fun u => by simp [asMatrix],?_⟩
  intro u v
  unfold asMatrix
  split <;> simp

lemma independence_iff (h : Mask A) (link : ∀ u v, A u v = 1 ↔ G.Adj u v) (T : Finset V) :
    independent A T ↔ G.IsIndepSet T := by
  rw [isIndepSet_iff]
  constructor
  · intro ind u hu v hv _ adj
    have := (link _ _).mpr adj
    have := ind u hu v hv
    omega
  · intro ind u hu v hv
    by_cases eq : u = v
    · subst v
      exact h.diag u
    have no : A u v ≠ 1 := fun e => ind hu hv eq ((link _ _).mp e)
    have := h.bit u v
    omega

variable [Fintype V]

lemma degree_iff (h : Mask A) (link : ∀ u v, A u v = 1 ↔ G.Adj u v) (d : ℕ) :
    regular A d ↔ G.IsRegularOfDegree d := by
  have deg : ∀ u, row A u = (G.degree u : ℤ) := by
    intro u
    have eq : G.neighborFinset u = univ.filter (fun v => A u v = 1) := by
      ext v
      simp [link]
    rw [← card_neighborFinset_eq_degree,eq,← sum_boole]
    refine sum_congr rfl fun v _ => ?_
    have := h.bit u v
    split <;> omega
  simp only [regular,SimpleGraph.IsRegularOfDegree,deg,Nat.cast_inj]

lemma bound_iff (h : Mask A) (link : ∀ u v, A u v = 1 ↔ G.Adj u v) (a : ℕ) :
    bound A a ↔ G.indepNum ≤ a := by
  constructor
  · intro hb
    obtain ⟨T,hi⟩ := exists_isNIndepSet_indepNum (G := G)
    exact hi.card_eq ▸ hb T ((independence_iff h link T).mpr hi.isIndepSet)
  · intro le T hi
    exact ((independence_iff h link T).mp hi).card_le_indepNum.trans le

/-- No assumption about a matrix representation is needed on the input. -/
theorem feasible_graph_iff {a d : ℕ} :
    feasible V d a ↔ ∃ G : SimpleGraph V, G.IsRegularOfDegree d ∧ G.indepNum ≤ a := by
  constructor
  · rintro ⟨A,h,r,b⟩
    have link : ∀ u v, A u v = 1 ↔ (asGraph h).Adj u v := fun _ _ => Iff.rfl
    exact ⟨_,(degree_iff h link d).mp r,(bound_iff h link a).mp b⟩
  · rintro ⟨G,hr,hi⟩
    have link : ∀ u v, asMatrix G u v = 1 ↔ G.Adj u v := by
      intro u v
      simp [asMatrix]
    have h := matrix_mask G
    exact ⟨_,h,(degree_iff h link d).mpr hr,(bound_iff h link a).mpr hi⟩

end Zykov
