import Cazenave.EdgeSum
import Cazenave.RankTrace

/-! Normalized adjacency. Its spectrum lies in [-1,1]. Its product with
the adjacency matrix has trace twice the Randić index. -/
namespace RankBounds
open SimpleGraph Matrix Real Finset DiameterQuestion
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def scale (i : V) : ℝ := 1 / √(G.degree i : ℝ)

def normAdj : Matrix V V ℝ :=
  diagonal (scale G) * G.adjMatrix ℝ * diagonal (scale G)

theorem norm_entry (i j : V) : normAdj G i j =
    scale G i * G.adjMatrix ℝ i j * scale G j := by
  rw [normAdj,Matrix.mul_diagonal,Matrix.diagonal_mul]

theorem norm_herm : (normAdj G).IsHermitian := by
  rw [IsHermitian,conjTranspose_eq_transpose_of_trivial]
  ext i j
  rw [transpose_apply,norm_entry,norm_entry]
  have he : G.adjMatrix ℝ j i = G.adjMatrix ℝ i j :=
    congrArg (fun M : Matrix V V ℝ => M i j) (G.isSymm_adjMatrix)
  rw [he]
  ring

theorem norm_rank : (normAdj G).rank ≤ (G.adjMatrix ℝ).rank :=
  (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

@[simp] theorem norm_diag (i : V) : normAdj G i i = 0 := by
  simp [norm_entry,adjMatrix_apply]

theorem norm_trace : (normAdj G).trace = 0 := by simp [Matrix.trace]

theorem norm_trace_adj :
    (normAdj G * G.adjMatrix ℝ).trace = 2 * index G := by
  rw [DiameterGap.index_eq_randic,RandicGap.randic,
    show ∀ r : ℝ, 2 * (r/2) = r by intro; ring,Matrix.trace,RandicGap.form]
  refine sum_congr rfl fun i _ => ?_
  rw [diag_apply,Matrix.mul_apply,RandicGap.row,RandicGap.nbr,sum_filter,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : G.Adj i j
  · simp [norm_entry,adjMatrix_apply,h,h.symm,RandicGap.weight,
      DiameterGap.univ_degree,scale]
  · have h' : ¬G.Adj j i := fun e => h e.symm
    simp [norm_entry,adjMatrix_apply,h,h']

theorem norm_trace_neg_lap :
    (normAdj G * -(G.lapMatrix ℝ)).trace = 2 * index G := by
  have h : (normAdj G * G.degMatrix ℝ).trace = 0 := by
    simp [Matrix.trace, degMatrix, Matrix.mul_diagonal]
  rw [Matrix.mul_neg,lapMatrix,Matrix.mul_sub,Matrix.trace_neg,Matrix.trace_sub,
    h,norm_trace_adj,zero_sub,neg_neg]

omit [DecidableEq V] in
theorem abs_adj (f : V → ℝ) :
    |f ⬝ᵥ (G.adjMatrix ℝ *ᵥ f)| ≤ (fun i => |f i|) ⬝ᵥ
      (G.adjMatrix ℝ *ᵥ (fun i => |f i|)) := by
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun i _ => ?_
  rw [abs_mul,G.adjMatrix_mulVec_apply,G.adjMatrix_mulVec_apply]
  exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (abs_nonneg _)

theorem lap_nonneg (f : V → ℝ) : 0 ≤ f ⬝ᵥ (G.lapMatrix ℝ *ᵥ f) := by
  simpa only [star_trivial] using (G.posSemidef_lapMatrix ℝ).dotProduct_mulVec_nonneg f

variable [Nontrivial V]

theorem norm_contract (hc : G.Connected) (f : V → ℝ) :
    |f ⬝ᵥ (normAdj G *ᵥ f)| ≤ f ⬝ᵥ f := by
  let t := diagonal (scale G) *ᵥ f
  let g := fun i => |t i|
  have he : f ᵥ* diagonal (scale G) = t := by
    ext i
    rw [vecMul_diagonal]
    simp only [t,mulVec_diagonal,mul_comm]
  rw [normAdj,← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,he]
  have h := lap_nonneg G g
  rw [lapMatrix,sub_mulVec,dotProduct_sub] at h
  apply (abs_adj G t).trans
  apply (sub_nonneg.mp h).trans
  rw [G.dotProduct_mulVec_degMatrix]
  apply le_of_eq
  refine sum_congr rfl fun i _ => ?_
  have hd : 0 < (G.degree i:ℝ) := by exact_mod_cast hc.preconnected.degree_pos_of_nontrivial i
  change (G.degree i:ℝ) * |t i| * |t i| = f i * f i
  rw [mul_assoc,← sq,sq_abs]
  simp only [t,mulVec_diagonal,scale,mul_pow,div_pow,Real.sq_sqrt hd.le]
  field_simp

theorem norm_eig_bound (hc : G.Connected) (i : V) :
    |(norm_herm G).eigenvalues i| ≤ 1 := by
  have h := norm_contract G hc ((norm_herm G).eigenvectorBasis i).ofLp
  rw [(norm_herm G).mulVec_eigenvectorBasis,dotProduct_smul,unit_col] at h
  simpa using h

end
end RankBounds
