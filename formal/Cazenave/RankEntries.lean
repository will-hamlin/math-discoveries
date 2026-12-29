import Cazenave.RankProduct

/-! Read the equality identities one matrix entry at a time. -/
namespace RankBounds
open Matrix Real Finset SimpleGraph DiameterQuestion
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
  [DecidableRel G.Adj]

theorem norm_pos_iff (i j : V) : 0 < normAdj G i j ↔ G.Adj i j := by
  by_cases h : G.Adj i j
  · have ha := h.degree_pos_left
    have hb := h.degree_pos_right
    simp only [h,iff_true,norm_entry,adjMatrix_apply,if_true,scale]
    positivity
  · simp [norm_entry,adjMatrix_apply,h]

theorem norm_nn (i j : V) : 0 ≤ normAdj G i j := by
  by_cases h : G.Adj i j
  · exact ((norm_pos_iff G i j).mpr h).le
  · simp [norm_entry,adjMatrix_apply,h]

theorem norm_off {i j : V} (h : ¬G.Adj i j) : normAdj G i j = 0 := by
  simp [norm_entry,adjMatrix_apply,h]

omit [DecidableEq V] in
theorem adj_mul (M : Matrix V V ℝ) (i j : V) :
    (G.adjMatrix ℝ * M) i j = ∑ a ∈ G.neighborFinset i, M a j := by
  change (G.adjMatrix ℝ *ᵥ M.col j) i = _
  rw [adjMatrix_mulVec_apply]
  rfl

variable [Nontrivial V]

theorem three_steps (hc : G.Connected)
    (eq : index G = (((G.adjMatrix ℝ).rank / 2 : ℕ) : ℝ) * rho G)
    {x y z w : V} (a : G.Adj x y) (b : G.Adj y z) (c : G.Adj z w) : G.Adj x w := by
  have e := congrArg (fun A : Matrix V V ℝ => A x w) (adj_product G hc eq)
  dsimp only [Matrix.smul_apply,smul_eq_mul] at e
  simp_rw [adj_mul] at e
  by_contra h
  rw [norm_off G h,mul_zero] at e
  have one := (sum_eq_zero_iff_of_nonneg
    (fun i _ => sum_nonneg (fun j _ => norm_nn G j w))).mp e y (by simpa using a)
  have two := (sum_eq_zero_iff_of_nonneg (fun i _ => norm_nn G i w)).mp one z (by simpa using b)
  exact ((norm_pos_iff G z w).mpr c).ne' two

theorem lap_missing (hc : G.Connected)
    (eq : index G = (((G.adjMatrix ℝ).rank / 2 : ℕ) : ℝ) * mu G / 2)
    (i j : V) :
    (mu G - (G.degree i:ℝ)) * normAdj G i j =
      ∑ k ∈ univ.filter (fun k => ¬G.Adj i k), normAdj G k j := by
  let Q := (mu G • (1 : Matrix V V ℝ) - G.lapMatrix ℝ) * normAdj G
  have col : G.lapMatrix ℝ *ᵥ Q.col j = 0 := by
    funext v
    exact congrArg (fun A : Matrix V V ℝ => A v j) (lap_product G hc eq)
  have same : Q i j = Q j j :=
    (G.lapMatrix_mulVec_eq_zero_iff_forall_reachable.mp col) i j (hc i j)
  have comp (x : V) : Q x j = (mu G - (G.degree x:ℝ)) * normAdj G x j +
      ∑ k ∈ G.neighborFinset x, normAdj G k j := by
    change ((mu G • (1 : Matrix V V ℝ) - G.lapMatrix ℝ) *ᵥ (normAdj G).col j) x = _
    rw [sub_mulVec,smul_mulVec,one_mulVec,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
      lapMatrix_mulVec_apply]
    simp only [Matrix.col,transpose_apply]
    ring
  have total : ∑ k ∈ G.neighborFinset j, normAdj G k j = ∑ k, normAdj G k j := by
    apply sum_subset (subset_univ _)
    intro k _ hk
    exact norm_off G (fun h => hk (by simpa using h.symm))
  rw [comp,comp,norm_diag,mul_zero,zero_add,total,neighborFinset_eq_filter,
    ← sum_filter_add_sum_filter_not univ (G.Adj i) (fun k => normAdj G k j)] at same
  rw [add_comm] at same
  exact add_left_cancel same

end
end RankBounds
