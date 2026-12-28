import Cazenave.Long
import Cazenave.Geodesic
import Cazenave.Core
import Cazenave.EdgeSum

/-!
An unconditional maximum-degree inequality for a finite connected graph.
The Randić sum is half the oriented sum on the whole vertex type.
-/
namespace DiameterGap
open SimpleGraph Real Finset RandicGap
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V] [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem min_one (h : G.Connected) (v : V) : 1 ≤ deg G univ v := by
  rw [univ_degree]
  exact_mod_cast h.preconnected.degree_pos_of_nontrivial v

omit [Nontrivial V] in
theorem max_bound (v : V) : deg G univ v ≤ G.maxDegree := by
  rw [univ_degree]
  exact_mod_cast G.degree_le_maxDegree v

theorem root_degree (h : G.Connected) : √(G.maxDegree:ℝ) ≤ randic G univ := by
  obtain ⟨v,hv⟩ := G.exists_maximal_degree_vertex
  have hd : (G.maxDegree:ℝ) ≤ ((univ : Finset V).card:ℝ)-1 := by
    rw [hv,← univ_degree]
    exact deg_le (mem_univ v)
  have ht := degree_lower (G:=G) (S:=univ) (show (0:ℝ)<1 by norm_num)
    (fun u _ ↦ min_one G h u) (fun _ hu ↦ deg_le hu)
  have hc : (1:ℝ) ≤ (univ : Finset V).card := by
    linarith [min_one G h v,deg_le (G:=G) (mem_univ v)]
  rw [one_mul,add_sub_cancel,div_mul_cancel₀ _ (by linarith : ((univ:Finset V).card:ℝ) ≠ 0)] at ht
  exact (Real.sqrt_le_sqrt hd).trans ht

/-- No spectral assumption or preselected path enters the degree bound. -/
theorem diameter_degree (h : G.Connected) :
    (G.diam:ℝ) + log (G.maxDegree:ℝ) < 2 * randic G univ := by
  obtain ⟨a,b,hab⟩ := SimpleGraph.exists_dist_eq_diam (G:=G)
  obtain ⟨p,hp⟩ := h.exists_walk_length_eq_dist a b
  have hpos : (0:ℝ) < G.maxDegree := by linarith [max_bound G a,min_one G h a]
  have hr := root_degree G h
  by_cases small : G.diam ≤ 1
  · have hln := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hpos)
    rw [Real.log_sqrt hpos.le] at hln
    have hs : (G.diam:ℝ) ≤ 1 := by exact_mod_cast small
    linarith
  have htwo := (two_neighbors p h hp (by omega)).trans (max_bound G _)
  by_cases h2 : G.diam ≤ 2
  · exact small_diameter (by exact_mod_cast h2) hpos le_rfl (by linarith) hr
  have path := from_walk p h hp (by omega)
  have hmax : ∃ u ∈ (univ : Finset V), deg G univ u = G.maxDegree := by
    obtain ⟨u,hu⟩ := G.exists_maximal_degree_vertex
    exact ⟨u,mem_univ _,by rw [univ_degree,hu]⟩
  have res := path.long_log (fun u _ ↦ min_one G h u) (fun u _ ↦ max_bound G u) htwo hmax
  rw [card_vertices p h hp,Nat.cast_add,Nat.cast_one, hp, hab] at res
  linarith

theorem diameter_log (h : G.Connected) {ρ : ℝ} (hρ : 0 < ρ) (hmax : ρ ≤ G.maxDegree) :
    (G.diam:ℝ) + log ρ < 2 * randic G univ := by
  linarith only [Real.log_le_log hρ hmax,diameter_degree G h]

#print axioms diameter_degree
#print axioms diameter_log
end
end DiameterGap
