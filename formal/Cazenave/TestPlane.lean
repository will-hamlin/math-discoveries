import Cazenave.Second
import Cazenave.EdgeSum

/-! Two reusable estimates for finite graphs. A plane obstructs every
codimension-one upper bound. The Randić index never exceeds half the order.
-/
namespace BridgeRadius
open SimpleGraph Real Finset RandicGap RandicGap.Removal
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
  [DecidableRel G.Adj]

theorem index_upper : DiameterQuestion.index G ≤ (Fintype.card V:ℝ)/2 := by
  rw [DiameterGap.index_eq_randic,randic]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  let w := weight G univ
  let q := fun v ↦ (w v)^2
  let o := fun _ : V ↦ (1:ℝ)
  have hs : form G univ q o ≤ (Fintype.card V:ℝ) := by
    calc
      _ ≤ ∑ _v : V, (1:ℝ) := by
        refine sum_le_sum fun v _ ↦ ?_
        have hr : row G univ o v = deg G univ v := by
          simp [o,row,deg]
        rw [hr]
        change (1 / √(deg G univ v))^2 * _ ≤ _
        rw [div_pow,Real.sq_sqrt (by unfold deg; positivity),one_pow]
        by_cases h : deg G univ v = 0
        · simp [h]
        · rw [div_mul_cancel₀ _ h]
      _ = _ := by simp
  have hm : 2 * form G univ w w ≤ form G univ q o + form G univ o q := by
    unfold form
    rw [mul_sum,← sum_add_distrib]
    refine sum_le_sum fun v _ ↦ ?_
    simp only [row,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun u _ ↦ ?_
    dsimp [o,q]
    linarith only [sq_nonneg (w v-w u)]
  rw [form_symm G univ o q] at hm
  change form G univ w w ≤ _
  linarith only [hs,hm]

variable [Nontrivial V]

omit [Nontrivial V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem parseval (b : OrthonormalBasis V ℝ (EuclideanSpace ℝ V)) (x y : V → ℝ) :
    ∑ v, x v*y v = ∑ i, (∑ v, x v*(b i).ofLp v)*(∑ v, y v*(b i).ofLp v) := by
  have eq := b.sum_inner_mul_inner (WithLp.toLp 2 x) (WithLp.toLp 2 y)
  simpa [PiLp.inner_apply,RCLike.inner_apply,mul_comm] using eq.symm

omit [Nontrivial V] in
/-- Expand in an eigenbasis. Only the directions outside the proposed bound
must be proved orthogonal to the test vector. -/
theorem spectral_upper (x : V → ℝ) (B : ℝ)
    (h : ∀ i, (∑ v, x v * ((G.isHermitian_adjMatrix ℝ).eigenvectorBasis i).ofLp v) = 0 ∨
      (G.isHermitian_adjMatrix ℝ).eigenvalues i ≤ B) :
    form G univ x x ≤ B * ∑ v, (x v)^2 := by
  let A := G.isHermitian_adjMatrix ℝ
  let E := fun i ↦ (A.eigenvectorBasis i).ofLp
  let c := fun i ↦ ∑ v, x v*E i v
  have he (i) : ∑ v, row G univ x v * E i v = A.eigenvalues i * c i := by
    calc
      _ = form G univ (E i) x := by simp [form,mul_comm]
      _ = form G univ x (E i) := form_symm G univ (E i) x
      _ = _ := by
        unfold c form E
        rw [mul_sum]
        refine sum_congr rfl fun v _ ↦ ?_
        rw [full_row,A.mulVec_eigenvectorBasis,Pi.smul_apply,smul_eq_mul]
        ring
  unfold form
  simp only [sq]
  rw [parseval A.eigenvectorBasis x (row G univ x),parseval A.eigenvectorBasis x x,mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  change c i * (∑ v, row G univ x v * E i v) ≤ B * (c i * c i)
  rw [he,mul_left_comm]
  rcases h i with h0 | ht
  · have hc : c i = 0 := h0
    simp [hc]
  exact mul_le_mul_of_nonneg_right ht (mul_self_nonneg _)

theorem top_rayleigh (x : V → ℝ) :
    form G univ x x ≤ DiameterQuestion.rho G * ∑ v, (x v)^2 := by
  apply spectral_upper
  intro i
  exact Or.inr ((G.isHermitian_adjMatrix ℝ).eigenvalues₀_antitone (show
    (⟨0,Fintype.card_pos⟩ : Fin (Fintype.card V)) ≤
      (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V)) :
        Fin (Fintype.card V) ≃ V).symm i from Nat.zero_le _))

/-- Outside one leading direction the quadratic form is bounded by λ₂ times the norm squared. -/
theorem second_section :
    ∃ z : V → ℝ, ∀ x : V → ℝ, ∑ v, x v*z v = 0 →
      form G univ x x ≤ second G * ∑ v, (x v)^2 := by
  let A := G.isHermitian_adjMatrix ℝ
  let E := fun i ↦ (A.eigenvectorBasis i).ofLp
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin _)
  let top := e ⟨0,Fintype.card_pos⟩
  refine ⟨E top, fun x hx ↦ ?_⟩
  apply spectral_upper
  intro i
  by_cases hi : i = top
  · exact Or.inl (hi ▸ hx)
  have ht : A.eigenvalues i ≤ second G := by
    change A.eigenvalues₀ (e.symm i) ≤ A.eigenvalues₀ ⟨1,Fintype.one_lt_card⟩
    apply A.eigenvalues₀_antitone
    change 1 ≤ (e.symm i).val
    apply Nat.one_le_iff_ne_zero.mpr
    intro h
    exact hi (e.symm_apply_eq.mp (Fin.ext h))
  exact Or.inr ht

/-- Use any two test vectors. A strict lower Rayleigh bound on their entire plane
then forces a strict lower bound on λ₂ with multiplicity. -/
theorem test_plane (u v : V → ℝ) :
    ∃ a b : ℝ, 0 < a^2+b^2 ∧
      form G univ (a • u + b • v) (a • u + b • v) ≤
      second G * ∑ i, ((a • u + b • v) i)^2 := by
  obtain ⟨z,hz⟩ := second_section G
  let p := ∑ i, u i*z i
  let q := ∑ i, v i*z i
  by_cases hp : p = 0
  · exact ⟨1,0,by norm_num,hz _ (by simpa using hp)⟩
  refine ⟨q,-p,add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (neg_ne_zero.mpr hp)),hz _ ?_⟩
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,mul_assoc,sum_add_distrib,← mul_sum]
  change q*p + -p*q = 0
  ring

#print axioms index_upper
#print axioms second_section
#print axioms test_plane

end
end BridgeRadius
