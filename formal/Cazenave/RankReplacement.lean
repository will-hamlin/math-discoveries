import Cazenave.RankCeilings
import Cazenave.SignMass
import Cazenave.RankNormalize
import Cazenave.Answer

/-! Work in the eigenbasis of normalized adjacency and bound the
quadratic form of a second matrix on unit vectors. No simultaneous
diagonalization is assumed. -/
namespace RankBounds
open Matrix Real Finset DiameterQuestion SimpleGraph
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
  (G : SimpleGraph V) [DecidableRel G.Adj]

theorem trace_control (hc : G.Connected)
    (B : Matrix V V ℝ) (l u : ℝ) (hlu : l ≤ u)
    (hb : ∀ f : V → ℝ, f ⬝ᵥ f = 1 → l ≤ f ⬝ᵥ (B *ᵥ f) ∧ f ⬝ᵥ (B *ᵥ f) ≤ u) :
    (normAdj G * B).trace ≤ (((G.adjMatrix ℝ).rank / 2 : ℕ) : ℝ) * (u-l) := by
  let h := norm_herm G
  have hz : ∑ i, h.eigenvalues i = 0 := h.trace_eq_sum_eigenvalues.symm.trans (norm_trace G)
  have hq := norm_rank G
  rw [h.rank_eq_card_non_zero_eigs,Fintype.card_subtype] at hq
  rw [trace_basis h]
  exact (mass_weighted h.eigenvalues _ l u hz
    (fun i => hb _ (unit_col h i))).trans
    (mul_le_mul_of_nonneg_right (mass_bound _ (norm_eig_bound G hc) hz _ hq)
      (sub_nonneg.mpr hlu))

theorem lap_test (f : V → ℝ) (hf : f ⬝ᵥ f = 1) :
    0 ≤ f ⬝ᵥ (G.lapMatrix ℝ *ᵥ f) ∧ f ⬝ᵥ (G.lapMatrix ℝ *ᵥ f) ≤ mu G := by
  refine ⟨lap_nonneg G f,?_⟩
  simpa only [hf,mul_one,mu] using ray_bound (G.isHermitian_lapMatrix ℝ) f

theorem adj_test (f : V → ℝ) (hf : f ⬝ᵥ f = 1) :
    -rho G ≤ f ⬝ᵥ (G.adjMatrix ℝ *ᵥ f) ∧ f ⬝ᵥ (G.adjMatrix ℝ *ᵥ f) ≤ rho G := by
  have he : (fun i => |f i|) ⬝ᵥ (fun i => |f i|) = 1 := by
    simpa only [dotProduct,← sq,sq_abs] using hf
  apply abs_le.mp
  apply (abs_adj G f).trans
  simpa only [he,mul_one,rho] using ray_bound (G.isHermitian_adjMatrix ℝ) (fun i => |f i|)

theorem lap_bound (hc : G.Connected) :
    index G ≤ (((G.adjMatrix ℝ).rank / 2 : ℕ) : ℝ) * mu G / 2 := by
  have hm : 0 ≤ mu G := by
    obtain ⟨i⟩ := (inferInstance : Nonempty V)
    have h := lap_test G _ (unit_col (norm_herm G) i)
    exact h.1.trans h.2
  have h := trace_control G hc (-(G.lapMatrix ℝ)) (-mu G) 0 (neg_nonpos.mpr hm)
    (fun f hf => by
      rw [neg_mulVec,dotProduct_neg]
      exact ⟨neg_le_neg (lap_test G f hf).2,neg_nonpos.mpr (lap_test G f hf).1⟩)
  rw [norm_trace_neg_lap,zero_sub,neg_neg] at h
  linarith

theorem adj_bound (hc : G.Connected) :
    index G ≤ (((G.adjMatrix ℝ).rank / 2 : ℕ) : ℝ) * rho G := by
  have hr := (DiameterGap.answered G hc).1
  have h := trace_control G hc (G.adjMatrix ℝ) (-rho G) (rho G) (by linarith) (adj_test G)
  rw [norm_trace_adj] at h
  linarith

theorem corrected : Corrected := by
  intro W _ _ _ H _ hc
  have hr := (DiameterGap.answered H hc).1
  have hhalf : 2 * (((H.adjMatrix ℝ).rank / 2 : ℕ) : ℝ) ≤ ((H.adjMatrix ℝ).rank:ℝ) := by
    exact_mod_cast (show 2 * ((H.adjMatrix ℝ).rank / 2) ≤ (H.adjMatrix ℝ).rank by omega)
  have ha := adj_bound H hc
  have h : index H ≤ ((H.adjMatrix ℝ).rank:ℝ) * rho H / 2 := by
    linarith only [ha,mul_le_mul_of_nonneg_right hhalf hr.le]
  refine ⟨lap_bound H hc,ha,h,?_⟩
  nlinarith only [h,sq_nonneg (((H.adjMatrix ℝ).rank:ℝ) - rho H)]

end
end RankBounds
