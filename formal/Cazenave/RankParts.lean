import Cazenave.RankEquality

/-! Count the parts by compressing vertices with identical open neighborhoods.
The principal submatrix on one vertex per part is the adjacency of a clique. -/
namespace RankBounds
open Matrix SimpleGraph Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableEq V] in
theorem different {i j : V} (h : G.Adj i j) : G.neighborFinset i ≠ G.neighborFinset j := by
  intro e
  have hi : j ∈ G.neighborFinset i := by simpa using h
  rw [e] at hi
  simp at hi

omit [DecidableEq V] in
theorem same_row {i j : V} (e : G.neighborFinset i = G.neighborFinset j) (k : V) :
    G.Adj i k ↔ G.Adj j k := by
  rw [← mem_neighborFinset,← mem_neighborFinset,e]

omit [DecidableEq V] in
theorem same_degree {i j : V} (e : G.neighborFinset i = G.neighborFinset j) :
    G.degree i = G.degree j := by
  rw [← card_neighborFinset_eq_degree,← card_neighborFinset_eq_degree,e]

theorem in_parts (i : V) : G.neighborFinset i ∈ parts G :=
  mem_image_of_mem _ (mem_univ _)

theorem two_parts [Nontrivial V] (hc : G.Connected) : 2 ≤ (parts G).card := by
  obtain ⟨x⟩ := (inferInstance : Nonempty V)
  obtain ⟨y,h⟩ := hc.preconnected.exists_adj_of_nontrivial x
  by_contra! he
  exact different G h (card_le_one.mp (by omega : (parts G).card ≤ 1)
    _ (in_parts G x) _ (in_parts G y))

private def pick (s : ↥(parts G)) : V := (mem_image.mp s.property).choose

private theorem pick_spec (s : ↥(parts G)) : G.neighborFinset (pick G s) = s.val :=
  (mem_image.mp s.property).choose_spec.2

theorem rank_le_parts : (G.adjMatrix ℝ).rank ≤ (parts G).card := by
  let P : Matrix V (↥(parts G)) ℝ :=
    fun i j => if j = ⟨G.neighborFinset i,in_parts G i⟩ then 1 else 0
  have e : G.adjMatrix ℝ = P * ((G.adjMatrix ℝ).submatrix (pick G) id) := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [P,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,if_true,
      submatrix_apply,id_eq]
    rw [adjMatrix_apply,adjMatrix_apply]
    exact if_congr (same_row G (pick_spec G ⟨_,in_parts G i⟩).symm j) rfl rfl
  rw [e]
  exact (Matrix.rank_mul_le_left _ _).trans (P.rank_le_card_width.trans (by simp))

private def clique (I : Type) [Fintype I] [DecidableEq I] : Matrix I I ℝ :=
  fun i j => if i = j then 0 else 1

private theorem clique_full (I : Type) [Fintype I] [DecidableEq I] (h : 2 ≤ Fintype.card I) :
    (clique I).rank = Fintype.card I := by
  have inj : Function.Injective (clique I).mulVecLin := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    have same (i : I) : v i = ∑ j, v j := by
      have zero : (clique I *ᵥ v) i = 0 := congrFun hv i
      have f (j : I) : clique I i j * v j = v j - (if i = j then v j else 0) := by
        by_cases e : i = j <;> simp [clique,e]
      simp only [mulVec,dotProduct,f,sum_sub_distrib,sum_ite_eq,mem_univ,if_true] at zero
      exact (sub_eq_zero.mp zero).symm
    have z : ∑ j, v j = 0 := by
      have total : ∑ j, v j = (Fintype.card I:ℝ) * ∑ j, v j := by
        simpa only [sum_const,card_univ,nsmul_eq_mul] using
          (sum_congr (s₁ := univ) rfl (fun i _ => same i))
      have size : (2:ℝ) ≤ Fintype.card I := by exact_mod_cast h
      exact (mul_eq_zero.mp (show ((Fintype.card I:ℝ)-1) * ∑ j, v j = 0 by
        linarith only [total])).resolve_left (by linarith)
    exact funext fun i => (same i).trans z
  rw [Matrix.rank,LinearMap.finrank_range_of_inj inj,
    Module.finrank_eq_card_basis (Pi.basisFun ℝ I)]

theorem rank_parts [Nontrivial V] (hc : G.Connected) (p : CompleteParts G) :
    (G.adjMatrix ℝ).rank = (parts G).card := by
  have e : (G.adjMatrix ℝ).submatrix (pick G) (pick G) = clique (↥(parts G)) := by
    ext i j
    rw [submatrix_apply,adjMatrix_apply]
    have h : G.Adj (pick G i) (pick G j) ↔ i ≠ j := by
      rw [p,pick_spec,pick_spec,Ne,Ne,Subtype.val_inj]
    by_cases t : i = j <;> simp [h,t,clique]
  have a := (G.adjMatrix ℝ).rank_submatrix_le (pick G) (pick G)
  have h : 2 ≤ Fintype.card (↥(parts G)) := by simpa using two_parts G hc
  rw [e,clique_full _ h,Fintype.card_coe] at a
  exact le_antisymm (rank_le_parts G) a

end
end RankBounds
