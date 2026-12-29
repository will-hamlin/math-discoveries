import Cazenave.Question

/-! Trace calculations for real symmetric matrices. -/
namespace RankBounds
open Matrix Real Finset
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {M : Matrix V V ℝ}

private theorem diag_form (h : M.IsHermitian) :
    M = (h.eigenvectorUnitary : Matrix V V ℝ) * diagonal h.eigenvalues *
      (h.eigenvectorUnitary : Matrix V V ℝ)ᵀ := by
  simpa [Unitary.conjStarAlgAut_apply,star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial,Function.comp_def] using h.spectral_theorem

theorem ray_bound [Nonempty V] (h : M.IsHermitian) (f : V → ℝ) :
    f ⬝ᵥ (M *ᵥ f) ≤ h.eigenvalues₀ ⟨0,Fintype.card_pos⟩ * (f ⬝ᵥ f) := by
  let U := (h.eigenvectorUnitary : Matrix V V ℝ)
  have hu : U * Uᵀ = 1 := by
    simpa [U,Unitary.coe_star,star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] using Unitary.coe_mul_star_self h.eigenvectorUnitary
  have hh : (Uᵀ *ᵥ f) ⬝ᵥ (Uᵀ *ᵥ f) = f ⬝ᵥ f := by
    rw [dotProduct_mulVec,vecMul_transpose,mulVec_mulVec,hu,one_mulVec]
  have he (i : V) : h.eigenvalues i ≤ h.eigenvalues₀ ⟨0,Fintype.card_pos⟩ :=
    h.eigenvalues₀_antitone (Nat.zero_le _)
  conv_lhs => rw [diag_form h,← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,
    ← mulVec_transpose]
  rw [← hh]
  unfold dotProduct
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [mulVec_diagonal]
  exact (mul_left_comm _ _ _).le.trans
    (mul_le_mul_of_nonneg_right (he i) (mul_self_nonneg _))

theorem trace_basis (h : M.IsHermitian) (B : Matrix V V ℝ) :
    (M * B).trace = ∑ i, h.eigenvalues i *
      ((h.eigenvectorBasis i).ofLp ⬝ᵥ (B *ᵥ (h.eigenvectorBasis i).ofLp)) := by
  let U := (h.eigenvectorUnitary : Matrix V V ℝ)
  have e : (M*B).trace = (diagonal h.eigenvalues * (Uᵀ * (B * U))).trace := by
    conv_lhs => rw [diag_form h,Matrix.mul_assoc,Matrix.mul_assoc,trace_mul_comm]
    simp only [U,Matrix.mul_assoc]
  rw [e,Matrix.trace]
  apply sum_congr rfl
  intro i _
  rw [diag_apply,diagonal_mul]
  simp only [Matrix.mul_apply,transpose_apply,U,
    h.eigenvectorUnitary_apply, dotProduct,mulVec]

theorem unit_col (h : M.IsHermitian) (i : V) :
    (h.eigenvectorBasis i).ofLp ⬝ᵥ (h.eigenvectorBasis i).ofLp = 1 := by
  have e := h.eigenvectorBasis.inner_eq_ite i i
  rw [PiLp.inner_apply] at e
  simpa [RCLike.inner_apply,dotProduct,sq] using e

end
end RankBounds
