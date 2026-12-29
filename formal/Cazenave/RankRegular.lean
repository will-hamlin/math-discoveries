import Cazenave.RankStructure

/-! The deficit from half the order is a Laplacian quadratic form.
For a connected graph the deficit vanishes exactly for equal degrees. -/
namespace RankBounds
open Matrix Real Finset SimpleGraph DiameterQuestion
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V] (G : SimpleGraph V)
  [DecidableRel G.Adj]

theorem deficit (hc : G.Connected) :
    scale G ⬝ᵥ (G.lapMatrix ℝ *ᵥ scale G) = Fintype.card V - 2 * index G := by
  have a : scale G ⬝ᵥ (G.adjMatrix ℝ *ᵥ scale G) = 2 * index G := by
    rw [← norm_trace_adj,Matrix.trace,dotProduct]
    refine sum_congr rfl fun i _ => ?_
    rw [diag_apply,Matrix.mul_apply,mulVec,dotProduct,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    by_cases h : G.Adj i j
    · simp [norm_entry,adjMatrix_apply,h,h.symm]
    · simp [norm_entry,adjMatrix_apply,h]
  rw [lapMatrix,sub_mulVec,dotProduct_sub,a,G.dotProduct_mulVec_degMatrix]
  congr 1
  calc
    _ = ∑ _i : V, (1:ℝ) := by
      refine sum_congr rfl fun i _ => ?_
      have hd : 0 < (G.degree i:ℝ) := by exact_mod_cast hc.preconnected.degree_pos_of_nontrivial i
      rw [mul_assoc,← sq,scale,div_pow,Real.sq_sqrt hd.le]
      field_simp
    _ = _ := by simp

theorem half_order (hc : G.Connected) : 2 * index G ≤ Fintype.card V :=
  sub_nonneg.mp ((deficit G hc) ▸ lap_nonneg G (scale G))

theorem regular_iff (hc : G.Connected) : 2 * index G = Fintype.card V ↔ EqualDegrees G := by
  rw [eq_comm,← sub_eq_zero,← deficit G hc,← toLinearMap₂'_apply',
    G.lapMatrix_toLinearMap₂'_apply'_eq_zero_iff_forall_reachable]
  constructor
  · intro h i j
    have m := h i j (hc i j)
    simp only [scale,one_div,_root_.inv_inj] at m
    have hs := congrArg (fun z : ℝ => z^2) m
    simp only [Real.sq_sqrt (Nat.cast_nonneg _)] at hs
    exact_mod_cast hs
  · intro h i j _
    rw [scale,scale,h i j]

omit [DecidableEq V] [Nontrivial V] in
private theorem sum_all (f : V → ℝ) :
    (∑ i : V, ∑ j : V, (f i - f j)^2) / 2 =
      (Fintype.card V:ℝ) * (f ⬝ᵥ f) - (∑ i, f i)^2 := by
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,
    ← mul_sum,← sum_mul,dotProduct,← sq]
  ring

theorem mu_order : mu G ≤ Fintype.card V := by
  let M := G.isHermitian_lapMatrix ℝ
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin _)
  let i := e ⟨0,Fintype.card_pos⟩
  let f : V → ℝ := (M.eigenvectorBasis i).ofLp
  have hi : M.eigenvalues i = mu G := by
    change M.eigenvalues₀ (e.symm (e ⟨0,Fintype.card_pos⟩)) = _
    rw [e.symm_apply_apply]
    rfl
  have unit : f ⬝ᵥ f = 1 := unit_col M i
  calc
    mu G = f ⬝ᵥ (G.lapMatrix ℝ *ᵥ f) := by
      rw [show G.lapMatrix ℝ *ᵥ f = M.eigenvalues i • f from M.mulVec_eigenvectorBasis i,
        dotProduct_smul,hi,unit,smul_eq_mul,mul_one]
    _ ≤ (∑ v : V, ∑ j : V, (f v - f j)^2) / 2 := by
      rw [← toLinearMap₂'_apply',G.lapMatrix_toLinearMap₂' ℝ]
      apply div_le_div_of_nonneg_right _ (by norm_num)
      refine sum_le_sum fun v _ => sum_le_sum fun j _ => ?_
      split
      · exact le_rfl
      · exact sq_nonneg _
    _ ≤ _ := by rw [sum_all,unit,mul_one]; exact sub_le_self _ (sq_nonneg _)

end
end RankBounds
