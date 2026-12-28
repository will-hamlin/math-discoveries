import Cazenave.Question
import Cazenave.Graph
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! Count directed edges first by source and then by the underlying unordered edge. -/
namespace DiameterGap
open SimpleGraph Real Finset DiameterQuestion RandicGap
noncomputable section

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem univ_degree (v : V) : deg G univ v = G.degree v := by
  have hn : nbr G univ v = G.neighborFinset v := by
    ext u
    simp only [mem_nbr,mem_univ, true_and,SimpleGraph.mem_neighborFinset]
  rw [deg,hn,G.card_neighborFinset_eq_degree]

variable [DecidableEq V]

theorem index_eq_randic : index G = randic G univ := by
  let f := fun d : G.Dart ↦ contribution G d.edge
  have hmap : ∀ d ∈ (univ : Finset G.Dart), d.edge ∈ G.edgeFinset :=
    fun d _ ↦ G.mem_edgeFinset.mpr d.edge_mem
  have edge : ∑ d, f d = 2 * index G := by
    rw [← sum_fiberwise_of_maps_to hmap f, index, mul_sum]
    refine sum_congr rfl fun e he ↦ ?_
    calc
      _ = ∑ _ ∈ univ.filter (fun d : G.Dart ↦ d.edge = e), contribution G e := by
        exact sum_congr rfl fun d hd ↦ congrArg (contribution G) (mem_filter.mp hd).2
      _ = _ := by rw [sum_const, G.dart_edge_fiber_card e (G.mem_edgeFinset.mp he),
                       nsmul_eq_mul]; norm_num
  have source : ∑ d, f d = form G univ (weight G univ) (weight G univ) := by
    rw [← sum_fiberwise univ (fun d : G.Dart ↦ d.toProd.1) f, form]
    refine sum_congr rfl fun v _ ↦ ?_
    have hj : Set.InjOn (G.dartOfNeighborSet v) ↑(univ : Finset (G.neighborSet v)) := by
      intro x _ y _ he
      exact Subtype.ext (congrArg (fun d : G.Dart ↦ d.toProd.2) he)
    have hn : ∀ w, w ∈ nbr G univ v ↔ w ∈ G.neighborSet v := by
      intro w
      simp [mem_nbr]
    rw [G.dart_fst_fiber, sum_image hj, row, sum_subtype _ hn, mul_sum]
    refine sum_congr rfl fun w _ ↦ ?_
    change 1 / √((G.degree v:ℝ) * G.degree w) = _
    rw [weight,weight,univ_degree,univ_degree,Real.sqrt_mul (by positivity)]
    simp [mul_comm]
  rw [randic, ← source,edge]
  ring

#print axioms index_eq_randic
end
end DiameterGap
