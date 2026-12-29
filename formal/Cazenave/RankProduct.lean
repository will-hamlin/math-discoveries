import Cazenave.RankEndpoint
import Cazenave.ChainGrowth

/-! Matrix consequences of equality. -/
namespace RankBounds
open Matrix Real Finset SimpleGraph DiameterQuestion
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V] (G : SimpleGraph V)
  [DecidableRel G.Adj]

theorem trace_product (hc : G.Connected) (B : Matrix V V ℝ) (sym : B.IsHermitian)
    {l u : ℝ} (hlu : l ≤ u) (rng : ∀ f : V → ℝ,
      l * (f ⬝ᵥ f) ≤ f ⬝ᵥ (B *ᵥ f) ∧ f ⬝ᵥ (B *ᵥ f) ≤ u * (f ⬝ᵥ f))
    (eq : (normAdj G * B).trace = (((G.adjMatrix ℝ).rank / 2 : ℕ) : ℝ) * (u-l)) :
    (u • (1 : Matrix V V ℝ) - B) * (B - l • (1 : Matrix V V ℝ)) * normAdj G = 0 := by
  let h := norm_herm G
  have hz : ∑ i, h.eigenvalues i = 0 := h.trace_eq_sum_eigenvalues.symm.trans (norm_trace G)
  have hq := norm_rank G
  rw [h.rank_eq_card_non_zero_eigs,Fintype.card_subtype] at hq
  apply at_endpoints h sym rng hz
  apply le_antisymm
  · rw [trace_basis h]
    exact mass_weighted h.eigenvalues _ l u hz fun i => by
      simpa only [unit_col,mul_one] using rng (h.eigenvectorBasis i).ofLp
  · rw [eq]
    exact mul_le_mul_of_nonneg_right (mass_bound _ (norm_eig_bound G hc) hz _ hq)
      (sub_nonneg.mpr hlu)

theorem lap_product (hc : G.Connected)
    (eq : index G = (((G.adjMatrix ℝ).rank / 2 : ℕ) : ℝ) * mu G / 2) :
    G.lapMatrix ℝ * ((mu G • (1 : Matrix V V ℝ) - G.lapMatrix ℝ) * normAdj G) = 0 := by
  have h := trace_product G hc _ (G.isHermitian_lapMatrix ℝ).neg
    (l := -mu G) (u := 0) (neg_nonpos.mpr (mu_nonneg G)) (fun f => by
      rw [neg_mulVec,dotProduct_neg,neg_mul,zero_mul]
      exact ⟨neg_le_neg (ray_bound (G.isHermitian_lapMatrix ℝ) f),neg_nonpos.mpr (lap_nonneg G f)⟩)
    (by rw [norm_trace_neg_lap,zero_sub,neg_neg]; linarith)
  rwa [zero_smul,zero_sub,neg_neg,neg_smul,neg_sub_neg,Matrix.mul_assoc] at h

theorem adj_product (hc : G.Connected)
    (eq : index G = (((G.adjMatrix ℝ).rank / 2 : ℕ) : ℝ) * rho G) :
    G.adjMatrix ℝ * (G.adjMatrix ℝ * normAdj G) = (rho G)^2 • normAdj G := by
  have hp := (DiameterGap.answered G hc).1
  have h := trace_product G hc _ (G.isHermitian_adjMatrix ℝ)
    (l := -rho G) (u := rho G) (by linarith) (fun f => by
      have hi : |f ⬝ᵥ (G.adjMatrix ℝ *ᵥ f)| ≤ rho G * (f ⬝ᵥ f) := by
        apply (abs_adj G f).trans
        have same : (fun i => |f i|) ⬝ᵥ (fun i => |f i|) = f ⬝ᵥ f := by
          simp only [dotProduct,← sq,sq_abs]
        simpa only [rho,same] using ray_bound (G.isHermitian_adjMatrix ℝ) (fun i => |f i|)
      rw [neg_mul]
      exact abs_le.mp hi)
    (by rw [norm_trace_adj,eq]; ring)
  rw [neg_smul,sub_neg_eq_add,sub_mul,mul_add,mul_add,smul_mul_assoc,
    Matrix.one_mul,smul_mul_assoc,Matrix.one_mul,mul_smul_comm,Matrix.mul_one,
    smul_smul,← sq] at h
  have e (a b c : Matrix V V ℝ) : a + b - (c + a) = b - c := by abel
  rw [e,sub_mul,smul_mul_assoc,Matrix.one_mul,Matrix.mul_assoc,sub_eq_zero] at h
  exact h.symm

end
end RankBounds
