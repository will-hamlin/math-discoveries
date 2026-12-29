import Cazenave.ChainSums
import Cazenave.HubSpectral
import Cazenave.Answer

/-! The old vertices have weight one. Give the additional vertices
weight two for adjacency and square root of k for the Laplacian. -/
namespace RankBounds
open SimpleGraph Matrix Real Finset DiameterQuestion
open scoped Classical
noncomputable section

theorem adj_upper {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (hw : ∀ i, 0 < w i) (b : ℝ)
    (row : ∀ i, ∑ j ∈ G.neighborFinset i, w j ≤ b * w i) : rho G ≤ b := by
  rw [DiameterGap.rho_eq_largest]
  apply sup'_le
  intro i _
  let M := G.isHermitian_adjMatrix ℝ
  let f : V → ℝ := ⇑(M.eigenvectorBasis i)
  have hev : G.adjMatrix ℝ *ᵥ f = M.eigenvalues i • f := M.mulVec_eigenvectorBasis i
  obtain ⟨v,_,hv⟩ := exists_max_image univ (fun j ↦ |f j| / w j) univ_nonempty
  let r := |f v| / w v
  have scale : r * w v = |f v| := div_mul_cancel₀ _ (hw v).ne'
  have bound (j : V) : |f j| ≤ r * w j := (div_le_iff₀ (hw j)).mp (hv j (mem_univ j))
  have rp : 0 ≤ r := div_nonneg (abs_nonneg _) (hw v).le
  have pos : 0 < |f v| := by
    by_contra! h
    have rz : r = 0 := by simp [r,le_antisymm h (abs_nonneg _)]
    apply M.eigenvectorBasis.orthonormal.ne_zero i
    ext j
    exact abs_nonpos_iff.mp (by simpa [rz] using bound j)
  apply le_of_mul_le_mul_right _ pos
  calc
    M.eigenvalues i * |f v| ≤ |M.eigenvalues i| * |f v| :=
      mul_le_mul_of_nonneg_right (le_abs_self _) pos.le
    _ = |(G.adjMatrix ℝ *ᵥ f) v| := by rw [hev,Pi.smul_apply,smul_eq_mul,abs_mul]
    _ = |∑ j ∈ G.neighborFinset v, f j| := by rw [G.adjMatrix_mulVec_apply]
    _ ≤ ∑ j ∈ G.neighborFinset v, |f j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ G.neighborFinset v, r * w j := sum_le_sum fun j _ => bound j
    _ = r * ∑ j ∈ G.neighborFinset v, w j := (mul_sum ..).symm
    _ ≤ r * (b * w v) := mul_le_mul_of_nonneg_left (row v) rp
    _ = b * |f v| := by rw [mul_left_comm,scale]

namespace Chain
variable {s k t : ℕ} [NeZero k]

theorem rho_upper (ht : t ≤ 1) : rho (graph s k t) ≤ (k:ℝ)+4 := by
  apply adj_upper _ (weight 1 2) (positive (by norm_num) (by norm_num))
  rintro (⟨i,u⟩ | (⟨i,u⟩ | (j|l)))
  · apply (from_x ht i u (by norm_num) 1).trans
    simp [weight]
    norm_num
  · apply (from_y ht i u (by norm_num) 1).trans
    simp [weight]
    norm_num
  · apply (from_z ht j (by norm_num) (by norm_num)).trans
    simp [weight]
    linarith
  · apply (from_w l (by norm_num) 1).trans
    simp [weight]
    linarith

omit [NeZero k] in
theorem weight_add (a b c : ℝ) (v : Vertex s k t) :
    c + weight a b v = weight (c+a) (c+b) v := by
  rcases v with _ | (_|_) <;> rfl

theorem mu_upper (ht : t ≤ 1) :
    mu (graph s k t) ≤ 2*(k:ℝ) + 2 + 2*√(k:ℝ) := by
  have hs := Real.sq_sqrt (Nat.cast_nonneg k : 0 ≤ (k:ℝ))
  have hk := NeZero.pos k
  have hp : 0 < √(k:ℝ) := by positivity
  apply lap_upper _ (weight 1 (√(k:ℝ))) (positive (by norm_num) hp)
  intro v
  simp_rw [weight_add]
  rcases v with ⟨i,u⟩ | (⟨i,u⟩ | (j|l))
  · simp only [weight]
    apply (from_x ht i u (by positivity) _).trans
    linarith
  · simp only [weight]
    apply (from_y ht i u (by positivity) _).trans
    linarith
  · simp only [weight]
    apply (from_z ht j (by positivity) (by positivity)).trans
    nlinarith
  · simp only [weight]
    apply (from_w l (by positivity) _).trans
    nlinarith

end Chain
end
end RankBounds
