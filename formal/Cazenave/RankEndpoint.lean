import Cazenave.RankReplacement

/-! Equality in the trace estimate forces each nonzero mode onto an
endpoint of the interval of quadratic forms. Consequently a quadratic
polynomial in the test matrix annihilates normalized adjacency. -/
namespace RankBounds
open Matrix Real Finset
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
private theorem saturated (a b : V → ℝ) (l u : ℝ) (hz : ∑ i, a i = 0)
    (hb : ∀ i, l ≤ b i ∧ b i ≤ u)
    (eq : ∑ i, a i * b i = mass a * (u-l)) (i : V) :
    (0 < a i → b i = u) ∧ (a i < 0 → b i = l) := by
  have pt (j : V) (_ : j ∈ (univ : Finset V)) :
      a j * (b j - l) ≤ max (a j) 0 * (u-l) :=
    mul_le_mul (le_max_left _ _) (sub_le_sub (hb j).2 (le_refl l))
      (sub_nonneg.mpr (hb j).1) (le_max_right _ _)
  have full : ∑ j, a j * (b j-l) = ∑ j, max (a j) 0 * (u-l) := by
    rw [← sum_mul]
    simp only [mul_sub,sum_sub_distrib,← sum_mul,hz,zero_mul,sub_zero]
    simpa only [mass,mul_sub] using eq
  have h := (sum_eq_sum_iff_of_le pt).mp full i (mem_univ _)
  constructor
  · intro hp
    rw [max_eq_left hp.le] at h
    exact sub_left_inj.mp (mul_left_cancel₀ hp.ne' h)
  · intro hn
    rw [max_eq_right hn.le,zero_mul] at h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hn.ne)

private theorem basis_zero {N M : Matrix V V ℝ} (h : N.IsHermitian)
    (b : ∀ i, M *ᵥ (h.eigenvectorBasis i).ofLp = 0) : M = 0 := by
  let U := (h.eigenvectorUnitary : Matrix V V ℝ)
  have hu : U * Uᵀ = 1 := by
    simpa [U,Unitary.coe_star,star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] using Unitary.coe_mul_star_self h.eigenvectorUnitary
  have r : M * U = 0 := by
    ext i j
    simpa only [Matrix.mul_apply,U,h.eigenvectorUnitary_apply,mulVec,dotProduct,
      Pi.zero_apply,Matrix.zero_apply] using congrFun (b j) i
  calc
    M = M * (U * Uᵀ) := by rw [hu,Matrix.mul_one]
    _ = 0 := by rw [← Matrix.mul_assoc,r,Matrix.zero_mul]

theorem at_endpoints {N B : Matrix V V ℝ} (h : N.IsHermitian) (sym : B.IsHermitian)
    {l u : ℝ} (rng : ∀ f : V → ℝ,
      l * (f ⬝ᵥ f) ≤ f ⬝ᵥ (B *ᵥ f) ∧ f ⬝ᵥ (B *ᵥ f) ≤ u * (f ⬝ᵥ f))
    (hz : ∑ i, h.eigenvalues i = 0)
    (eq : (N * B).trace = mass h.eigenvalues * (u-l)) :
    (u • (1 : Matrix V V ℝ) - B) * (B - l • (1 : Matrix V V ℝ)) * N = 0 := by
  have c (t : ℝ) : (t • (1 : Matrix V V ℝ)).IsHermitian := by
    simp [Matrix.IsHermitian]
  have lo : (B - l • (1 : Matrix V V ℝ)).PosSemidef := by
    apply PosSemidef.of_dotProduct_mulVec_nonneg (sym.sub (c l))
    intro f
    simpa only [star_trivial,sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,
      dotProduct_smul,smul_eq_mul,sub_nonneg] using (rng f).1
  have hi : (u • (1 : Matrix V V ℝ) - B).PosSemidef := by
    apply PosSemidef.of_dotProduct_mulVec_nonneg ((c u).sub sym)
    intro f
    simpa only [star_trivial,sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,
      dotProduct_smul,smul_eq_mul,sub_nonneg] using (rng f).2
  let v (i : V) := (h.eigenvectorBasis i).ofLp
  let b (i : V) := v i ⬝ᵥ (B *ᵥ v i)
  have bound (i : V) : l ≤ b i ∧ b i ≤ u := by
    simpa only [b,v,unit_col,mul_one] using rng (v i)
  rw [trace_basis h] at eq
  apply basis_zero h
  intro i
  have p := saturated h.eigenvalues b l u hz bound eq i
  rw [← mulVec_mulVec,h.mulVec_eigenvectorBasis,mulVec_smul,← mulVec_mulVec]
  rcases lt_trichotomy (h.eigenvalues i) 0 with neg|zero|pos
  · have k : (B - l • (1 : Matrix V V ℝ)) *ᵥ v i = 0 := by
      apply (lo.dotProduct_mulVec_zero_iff _).mp
      rw [star_trivial,sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,dotProduct_smul,
        smul_eq_mul,unit_col,mul_one]
      exact sub_eq_zero.mpr (p.2 neg)
    rw [k,mulVec_zero,smul_zero]
  · exact zero ▸ zero_smul _ _
  · have k : (u • (1 : Matrix V V ℝ) - B) *ᵥ v i = 0 := by
      apply (hi.dotProduct_mulVec_zero_iff _).mp
      rw [star_trivial,sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,dotProduct_smul,
        smul_eq_mul,unit_col,mul_one]
      exact sub_eq_zero.mpr (p.1 pos).symm
    have d : B *ᵥ v i = u • v i := by
      rw [sub_mulVec,smul_mulVec,one_mulVec,sub_eq_zero] at k
      exact k.symm
    have e : (B - l • (1 : Matrix V V ℝ)) *ᵥ v i = (u-l) • v i := by
      rw [sub_mulVec,smul_mulVec,one_mulVec,d,sub_smul]
    rw [e,mulVec_smul,k,smul_zero,smul_zero]

end
end RankBounds
