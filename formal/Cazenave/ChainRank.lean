import Cazenave.ChainGraph

/-! Compress each side to a representative. Every connector row is
the sum of two Y rows. The representative principal submatrix consists
of isolated edges, with one edge replaced by a triangle in the odd case. -/
namespace RankBounds.Chain
open Matrix SimpleGraph Finset
open scoped Classical
noncomputable section

abbrev Core (s t : ℕ) := Block s ⊕ (Block s ⊕ Fin t)

variable {s k t : ℕ} [NeZero k]

def rep : Core s t → Vertex s k t
  | .inl i => x i 0
  | .inr (.inl i) => y i 0
  | .inr (.inr l) => w l

def coeff : Matrix (Vertex s k t) (Core s t) ℝ := fun u j =>
  match u with
  | .inl (i,_) => if j = .inl i then 1 else 0
  | .inr (.inl (i,_)) => if j = .inr (.inl i) then 1 else 0
  | .inr (.inr (.inl m)) =>
    (if j = .inr (.inl m.castSucc) then 1 else 0) +
    (if j = .inr (.inl m.succ) then 1 else 0)
  | .inr (.inr (.inr l)) => if j = .inr (.inr l) then 1 else 0

theorem connector_row (j : Fin s) (v : Vertex s k t) :
    (graph s k t).adjMatrix ℝ (z j) v =
      (graph s k t).adjMatrix ℝ (y j.castSucc 0) v +
      (graph s k t).adjMatrix ℝ (y j.succ 0) v := by
  simp only [SimpleGraph.adjMatrix_apply]
  rcases v with ⟨i,a⟩ | (⟨i,a⟩ | (m|l)) <;>
    simp [graph,edge,z,y]
  have h : j.castSucc ≠ j.succ := by intro e; have := congrArg Fin.val e; simp at this
  by_cases e : i = j.castSucc
  · simp [e,h]
  · simp [e]

set_option maxHeartbeats 1200000 in
theorem factor :
    (graph s k t).adjMatrix ℝ =
      coeff * ((graph s k t).adjMatrix ℝ).submatrix rep id := by
  ext u v
  rw [Matrix.mul_apply]
  rcases u with ⟨i,a⟩ | (⟨i,a⟩ | (j|l))
  · simp only [coeff,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',mem_univ,if_true,rep,submatrix_apply,id_eq]
    simp only [SimpleGraph.adjMatrix_apply]
    rcases v with ⟨m,b⟩ | (⟨m,b⟩ | (m|r)) <;> simp [graph,edge,x]
  · simp only [coeff,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',mem_univ,if_true,rep,submatrix_apply,id_eq]
    simp only [SimpleGraph.adjMatrix_apply]
    rcases v with ⟨m,b⟩ | (⟨m,b⟩ | (m|r)) <;> simp [graph,edge,y]
  · simpa only [add_mul,sum_add_distrib,coeff,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',mem_univ,if_true,rep,submatrix_apply,id_eq,z] using connector_row j v
  · simp only [coeff,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',mem_univ,if_true,rep,submatrix_apply,id_eq,w]

theorem core_card : Fintype.card (Core s t) = 2*(s+1)+t := by
  simp [Core,Block]
  omega

theorem rank_upper : ((graph s k t).adjMatrix ℝ).rank ≤ 2*(s+1)+t := by
  rw [factor,← core_card]
  exact (Matrix.rank_mul_le_left _ _).trans (rank_le_card_width _)

def small (s k t : ℕ) [NeZero k] : Matrix (Core s t) (Core s t) ℝ :=
  ((graph s k t).adjMatrix ℝ).submatrix rep rep

theorem small_left (v : Core s t → ℝ) (i : Block s) :
    (small s k t *ᵥ v) (.inl i) =
      v (.inr (.inl i)) + if i = 0 then ∑ l, v (.inr (.inr l)) else 0 := by
  simp only [small,mulVec,dotProduct,Fintype.sum_sum_type,submatrix_apply,SimpleGraph.adjMatrix_apply]
  by_cases h : i = 0 <;> simp [graph,edge,rep,x,y,w,ite_mul,h]

theorem small_right (v : Core s t → ℝ) (i : Block s) :
    (small s k t *ᵥ v) (.inr (.inl i)) =
      v (.inl i) + if i = 0 then ∑ l, v (.inr (.inr l)) else 0 := by
  simp only [small,mulVec,dotProduct,Fintype.sum_sum_type,submatrix_apply,SimpleGraph.adjMatrix_apply]
  by_cases h : i = 0 <;> simp [graph,edge,rep,x,y,w,ite_mul,h]

theorem small_extra (v : Core s t → ℝ) (l : Fin t) :
    (small s k t *ᵥ v) (.inr (.inr l)) =
      v (.inl 0) + v (.inr (.inl 0)) := by
  simp only [small,mulVec,dotProduct,Fintype.sum_sum_type,submatrix_apply,SimpleGraph.adjMatrix_apply]
  simp [graph,edge,rep,x,y,w,ite_mul]

theorem small_injective (ht : t ≤ 1) :
    Function.Injective (small s k t).mulVecLin := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v h
  have vanish (i : Core s t) : (small s k t *ᵥ v) i = 0 := congrFun h i
  have extra (l : Fin t) : v (.inr (.inr l)) = 0 := by
    have a := vanish (.inl 0)
    have b := vanish (.inr (.inl 0))
    have c := vanish (.inr (.inr l))
    have one : ∑ j : Fin t, v (.inr (.inr j)) = v (.inr (.inr l)) := by
      apply sum_eq_single_of_mem l (mem_univ _)
      intro j _ hj
      exact (hj (Fin.ext (by omega))).elim
    rw [small_left,if_pos rfl,one] at a
    rw [small_right,if_pos rfl,one] at b
    rw [small_extra] at c
    linarith
  funext i
  rcases i with i|(i|l)
  · simpa [small_right,extra] using vanish (.inr (.inl i))
  · simpa [small_left,extra] using vanish (.inl i)
  · exact extra l

theorem rank_exact (ht : t ≤ 1) : ((graph s k t).adjMatrix ℝ).rank = 2*(s+1)+t := by
  refine le_antisymm rank_upper ?_
  have h : (small s k t).rank = 2*(s+1)+t := by
    rw [Matrix.rank,LinearMap.finrank_range_of_inj (small_injective ht),
      Module.finrank_eq_card_basis (Pi.basisFun ℝ _),core_card]
  rw [← h]
  exact Matrix.rank_submatrix_le _ _ _

end
end RankBounds.Chain
