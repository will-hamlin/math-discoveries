import Cazenave.Bound
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.Analysis.Matrix.Spectrum

/-!
The largest real eigenvalue of the adjacency matrix, with positivity from
the trace and the upper bound from a largest coordinate of an eigenvector.
-/
namespace DiameterGap
open SimpleGraph Matrix Real Finset RandicGap
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
  (G : SimpleGraph V) [DecidableRel G.Adj]

def largest : ℝ :=
  univ.sup' univ_nonempty (G.isHermitian_adjMatrix ℝ).eigenvalues

theorem largest_pos (h : G.Connected) : 0 < largest G := by
  let A := G.isHermitian_adjMatrix ℝ
  by_contra! htop
  have hn : ∀ i ∈ univ, A.eigenvalues i ≤ 0 := by
    intro i hi
    exact (le_sup' A.eigenvalues hi).trans htop
  have hs : ∑ i, A.eigenvalues i = 0 := by
    simpa [Matrix.trace,SimpleGraph.adjMatrix_apply] using A.trace_eq_sum_eigenvalues.symm
  have hz : A.eigenvalues = 0 := by
    funext i
    exact (sum_eq_zero_iff_of_nonpos hn).mp hs i (mem_univ i)
  have hem := A.eigenvalues_eq_zero_iff.mp hz
  obtain ⟨v⟩ := (inferInstance : Nonempty V)
  obtain ⟨u,hu⟩ := h.preconnected.exists_adj_of_nontrivial v
  have hentry := congrArg (fun M : Matrix V V ℝ ↦ M v u) hem
  simp [SimpleGraph.adjMatrix_apply,hu] at hentry

omit [Nontrivial V] [DecidableEq V] in
theorem coordinate {x : V → ℝ} {ρ : ℝ} [Nonempty V]
    (hx : x ≠ 0) (h : G.adjMatrix ℝ *ᵥ x = ρ • x) : ρ ≤ G.maxDegree := by
  obtain ⟨v,_,hv⟩ := exists_max_image univ (fun i ↦ |x i|) univ_nonempty
  have hp : 0 < |x v| := by
    by_contra! he
    apply hx
    funext i
    exact abs_nonpos_iff.mp ((hv i (mem_univ i)).trans he)
  apply le_of_mul_le_mul_right _ hp
  calc
    ρ * |x v| ≤ |ρ| * |x v| := mul_le_mul_of_nonneg_right (le_abs_self ρ) hp.le
    _ = |(G.adjMatrix ℝ *ᵥ x) v| := by rw [h,Pi.smul_apply,smul_eq_mul,abs_mul]
    _ = |∑ w ∈ G.neighborFinset v, x w| := by rw [G.adjMatrix_mulVec_apply]
    _ ≤ ∑ w ∈ G.neighborFinset v, |x w| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ G.neighborFinset v, |x v| := sum_le_sum (fun i _ ↦ hv i (mem_univ i))
    _ = (G.degree v:ℝ) * |x v| := by rw [sum_const,nsmul_eq_mul,G.card_neighborFinset_eq_degree]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast G.degree_le_maxDegree v) hp.le

theorem largest_le : largest G ≤ G.maxDegree := by
  let A := G.isHermitian_adjMatrix ℝ
  apply sup'_le
  intro i _
  apply coordinate G _ (A.mulVec_eigenvectorBasis i)
  intro he
  apply A.eigenvectorBasis.orthonormal.ne_zero i
  ext j
  exact congrFun he j

theorem diameter_spectral (h : G.Connected) :
    (G.diam:ℝ) + Real.log (largest G) < 2 * randic G univ :=
  diameter_log G h (largest_pos G h) (largest_le G)

#print axioms largest_pos
#print axioms largest_le
#print axioms diameter_spectral
end
end DiameterGap
