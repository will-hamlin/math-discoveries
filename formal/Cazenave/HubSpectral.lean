import Cazenave.RankBoundsQuestion

namespace RankBounds
open SimpleGraph Matrix Real Finset
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
  (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A positive weight that controls the row sums of D + A gives an
upper bound on the largest eigenvalue of D - A. -/
theorem lap_upper (w : V → ℝ) (hw : ∀ i, 0 < w i) (b : ℝ)
    (row : ∀ i, ∑ j ∈ G.neighborFinset i, (w i + w j) ≤ b * w i) :
    mu G ≤ b := by
  let M := G.isHermitian_lapMatrix ℝ
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin _)
  let i := e ⟨0,Fintype.card_pos⟩
  let f : V → ℝ := ⇑(M.eigenvectorBasis i)
  have hne : f ≠ 0 := by
    intro h
    apply M.eigenvectorBasis.orthonormal.ne_zero i
    ext j
    exact congrFun h j
  have hev : G.lapMatrix ℝ *ᵥ f = mu G • f := by
    have h := M.mulVec_eigenvectorBasis i
    have hi : M.eigenvalues i = mu G := by
      change M.eigenvalues₀ (e.symm (e ⟨0,Fintype.card_pos⟩)) = _
      rw [e.symm_apply_apply]
      rfl
    rw [hi] at h
    exact h
  obtain ⟨v,_,hv⟩ := exists_max_image univ (fun j ↦ |f j| / w j) univ_nonempty
  let r := |f v| / w v
  have scale : r * w v = |f v| := div_mul_cancel₀ _ (hw v).ne'
  have bound (j : V) : |f j| ≤ r * w j := (div_le_iff₀ (hw j)).mp (hv j (mem_univ j))
  have rp : 0 ≤ r := div_nonneg (abs_nonneg _) (hw v).le
  have pos : 0 < |f v| := by
    by_contra! h
    have rz : r = 0 := by simp [r,le_antisymm h (abs_nonneg _)]
    apply hne
    funext j
    exact abs_nonpos_iff.mp (by simpa [rz] using bound j)
  apply le_of_mul_le_mul_right _ pos
  calc
    mu G * |f v| ≤ |mu G| * |f v| := mul_le_mul_of_nonneg_right (le_abs_self _) pos.le
    _ = |(G.lapMatrix ℝ *ᵥ f) v| := by rw [hev,Pi.smul_apply,smul_eq_mul,abs_mul]
    _ = |∑ j ∈ G.neighborFinset v, (f v - f j)| := by
      rw [G.lapMatrix_mulVec_apply,sum_sub_distrib,sum_const,
        G.card_neighborFinset_eq_degree,nsmul_eq_mul]
    _ ≤ ∑ j ∈ G.neighborFinset v, |f v - f j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ G.neighborFinset v, r * (w v + w j) := by
      apply sum_le_sum
      intro j _
      rw [mul_add]
      exact (abs_sub _ _).trans (add_le_add (bound v) (bound j))
    _ = r * ∑ j ∈ G.neighborFinset v, (w v + w j) := (mul_sum ..).symm
    _ ≤ r * (b * w v) := mul_le_mul_of_nonneg_left (row v) rp
    _ = b * |f v| := by rw [mul_left_comm,scale]

end
end RankBounds
