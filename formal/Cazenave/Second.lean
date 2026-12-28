import Cazenave.RemovalEnergy
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.Analysis.Matrix.Spectrum

/-! A variational upper bound for the second eigenvalue of the actual adjacency matrix. -/
namespace RandicGap.Removal
open SimpleGraph Matrix Real Finset
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
  (G : SimpleGraph V) [DecidableRel G.Adj]

def second := (G.isHermitian_adjMatrix ℝ).eigenvalues₀ ⟨1,Fintype.one_lt_card⟩

theorem lap_rank (h : G.Connected) : (G.lapMatrix ℝ).rank + 1 = Fintype.card V := by
  classical
  obtain ⟨v⟩ := (inferInstance : Nonempty V)
  have h1 : Fintype.card G.ConnectedComponent = 1 := by
    refine Fintype.card_eq_one_iff.mpr ⟨G.connectedComponentMk v, ?_⟩
    intro c
    exact h.preconnected.subsingleton_connectedComponent.elim c _
  rw [← h1,G.card_connectedComponent_eq_finrank_ker_toLin'_lapMatrix]
  change Module.finrank ℝ (LinearMap.range (G.lapMatrix ℝ).toLin') + _ = _
  rw [LinearMap.finrank_range_add_finrank_ker]
  simp

omit [Nontrivial V] [DecidableEq V] in
theorem full_row (x : V → ℝ) (v : V) :
    row G univ x v = (G.adjMatrix ℝ *ᵥ x) v := by
  have he : nbr G univ v = G.neighborFinset v := by
    ext u
    simp [mem_nbr]
  rw [row,he,SimpleGraph.adjMatrix_mulVec_apply]

omit [Nontrivial V] [DecidableEq V] in
private theorem weighted {x y : V → ℝ} {r t : ℝ}
    (hx : G.adjMatrix ℝ *ᵥ x = r • x) (hy : G.adjMatrix ℝ *ᵥ y = t • y)
    (hxx : ∑ v, x v * x v = 1) (hyy : ∑ v, y v * y v = 1)
    (hxy : ∑ v, x v * y v = 0) (a b : ℝ) :
    form G univ (a • x + b • y) (a • x + b • y) = r*a^2+t*b^2 ∧
    ∑ v, ((a • x + b • y) v)^2 = a^2 + b^2 := by
  constructor
  · calc
      _ = ∑ v, (r*a^2*(x v*x v)+t*b^2*(y v*y v)+(r+t)*a*b*(x v*y v)) := by
        refine sum_congr rfl fun v _ ↦ ?_
        simp only [full_row,mulVec_add,mulVec_smul,hx,hy,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
        ring
      _ = _ := by rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,hxx,hyy,hxy]; ring
  · calc
      _ = ∑ v, (a^2*(x v*x v)+b^2*(y v*y v)+2*a*b*(x v*y v)) := by
        refine sum_congr rfl fun v _ ↦ ?_
        simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
        ring
      _ = _ := by rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,hxx,hyy,hxy]; ring

/-- It suffices to bound the quadratic form on the kernel of any one linear functional. -/
theorem upper_second (L : (V → ℝ) →ₗ[ℝ] ℝ) (B : ℝ)
    (h : ∀ x, L x = 0 → form G univ x x ≤ B * ∑ v, (x v)^2) :
    second G ≤ B := by
  let A := G.isHermitian_adjMatrix ℝ
  let i : Fin (Fintype.card V) := ⟨0,Fintype.card_pos⟩
  let j : Fin (Fintype.card V) := ⟨1,Fintype.one_lt_card⟩
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin _)
  let E := fun k ↦ (A.eigenvectorBasis (e k)).ofLp
  have hv (k l) : ∑ v, E k v*E l v = if k=l then 1 else 0 := by
    have hr := A.eigenvectorBasis.inner_eq_ite (e k) (e l)
    rw [PiLp.inner_apply] at hr
    simpa [E,RCLike.inner_apply,mul_comm] using hr
  have ht : A.eigenvalues (e j) ≤ A.eigenvalues (e i) := by
    change A.eigenvalues₀ (e.symm (e j)) ≤ A.eigenvalues₀ (e.symm (e i))
    rw [e.symm_apply_apply,e.symm_apply_apply]
    exact A.eigenvalues₀_antitone (show i ≤ j by exact Nat.zero_le _)
  have hij : i ≠ j := by intro he; have := congrArg Fin.val he; norm_num [i,j] at this
  have he : ∃ a b : ℝ, 0 < a^2+b^2 ∧ L (a • E i + b • E j) = 0 := by
    by_cases hx : L (E i) = 0
    · exact ⟨1,0,by norm_num,by simp [hx]⟩
    · refine ⟨L (E j),-L (E i),add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (neg_ne_zero.mpr hx)),?_⟩
      rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
      ring
  obtain ⟨a,b,hp,h0⟩ := he
  have H := h _ h0
  obtain ⟨h1,h2⟩ := weighted G (A.mulVec_eigenvectorBasis (e i)) (A.mulVec_eigenvectorBasis (e j))
    (by simpa using hv i i) (by simpa using hv j j) (by simpa [hij] using hv i j) a b
  unfold E at H
  rw [h1,h2] at H
  have hj : second G = A.eigenvalues (e j) := by
    change A.eigenvalues₀ j = A.eigenvalues₀ (e.symm (e j))
    rw [e.symm_apply_apply]
  rw [hj]
  apply le_of_mul_le_mul_right _ hp
  linarith only [H,mul_le_mul_of_nonneg_right ht (sq_nonneg a)]

theorem second_bound (z : V) : second G ≤ √(budget G (univ.erase z)) := by
  apply upper_second G (LinearMap.proj z)
  intro x hz
  change x z = 0 at hz
  have hf := form_insert (G:=G) (S:=(univ : Finset V).erase z) (notMem_erase _ _) x
  have hs := sum_erase_eq_sub (f:=fun v ↦ (x v)^2) (mem_univ z)
  rw [hz,mul_zero,zero_mul,add_zero] at hf
  have hf' : form G univ x x = form G (univ.erase z) x x := by
    refine Eq.trans ?_ hf
    apply congrArg (fun T ↦ form G T x x)
    ext v
    simp [or_iff_not_imp_left]
  rw [hz,show (0:ℝ)^2 = 0 by norm_num,sub_zero] at hs
  rw [hf',← hs]
  exact rayleigh G _ x

#print axioms lap_rank
#print axioms upper_second
#print axioms second_bound
end
end RandicGap.Removal
