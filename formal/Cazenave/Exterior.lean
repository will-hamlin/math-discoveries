import Cazenave.Spine

/-!
Algebra of restricting the weighted adjacency form to a finite set P.
Keep the losses per incidence until the layer estimates have been summed.
-/
namespace DiameterGap
open Real Finset RandicGap
open scoped Classical
noncomputable section
set_option maxHeartbeats 850000

variable {V : Type*} (G : SimpleGraph V) (S P X : Finset V)

def chargeAt (i : V) := 2 * pathWeight G P i /
  (√(deg G S i) * (√(deg G S i) + √(deg G P i)))

private theorem swap (f : V → V → ℝ) :
    (∑ v ∈ X, ∑ i ∈ nbr G P v, f v i) = ∑ i ∈ P, ∑ v ∈ nbr G X i, f v i := by
  unfold nbr
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun v _ ↦ ?_
  by_cases h : G.Adj i v
  · simp [h,h.symm]
  · have h' : ¬G.Adj v i := fun e ↦ h e.symm
    simp [h,h']

theorem column (f : V → ℝ) :
    (∑ v ∈ X, ∑ i ∈ nbr G P v, f i) = ∑ i ∈ P, deg G X i * f i := by
  rw [swap G P X (fun _ i ↦ f i)]
  simp [sum_const,nsmul_eq_mul,deg]

variable {S P X}

private theorem apart : Disjoint P (S \ P) :=
  disjoint_left.mpr fun _ hP hX ↦ (mem_sdiff.mp hX).2 hP

theorem row_split (h : P ⊆ S) (f : V → ℝ) (v : V) :
    row G S f v = row G P f v + row G (S \ P) f v := by
  rw [row_full,row_full,row_full,← sum_union apart, union_sdiff_of_subset h]

theorem degree_split (h : P ⊆ S) (v : V) :
    deg G S v = deg G P v + deg G (S \ P) v := by
  have hr := row_split G h (fun _ ↦ 1) v
  simpa [row,deg] using hr

theorem split_form (h : P ⊆ S) (f : V → ℝ) :
    form G S f f = form G P f f + form G (S \ P) f f +
      2 * ∑ v ∈ S \ P, f v * row G P f v := by
  have hsym : (∑ i ∈ P,f i * row G (S \ P) f i) = ∑ v ∈ S \ P,f v * row G P f v := by
    unfold row
    simp_rw [mul_sum]
    rw [swap G (S \ P) P (fun i v ↦ f i*f v)]
    exact sum_congr rfl fun v _ ↦ sum_congr rfl fun i _ ↦ mul_comm _ _
  have hs := sum_union (f:=fun v ↦ f v*row G S f v)
    (show Disjoint P (S \ P) from apart)
  rw [union_sdiff_of_subset h] at hs
  unfold form
  rw [hs]
  simp_rw [row_split G h, mul_add, sum_add_distrib]
  rw [hsym]
  ring

private theorem convex (f g : V → ℝ) (h : ∀ i ∈ P, g i ≤ f i) :
    2 * form G P g f ≤ form G P f f + form G P g g := by
  have hr {v : V} : row G P g v ≤ row G P f v :=
    sum_le_sum fun i hi ↦ h i (nbr_sub G P v hi)
  have point : ∀ i ∈ P, g i * row G P f i + f i * row G P g i ≤
      f i * row G P f i + g i * row G P g i := by
    intro i hi
    linarith only [mul_nonneg (sub_nonneg.mpr (h i hi)) (sub_nonneg.mpr (hr (v:=i)))]
  have hs := sum_le_sum point
  rw [sum_add_distrib,sum_add_distrib] at hs
  change form G P g f + form G P f g ≤ form G P f f + form G P g g at hs
  rw [form_symm G P f g] at hs
  linarith

theorem path_loss (h : P ⊆ S) (hp : ∀ i ∈ P, 1 ≤ deg G P i) :
    form G P (weight G P) (weight G P) - form G P (weight G S) (weight G S) ≤
      ∑ v ∈ S \ P, ∑ i ∈ nbr G P v, chargeAt G S P i := by
  have hdeg (i : V) : deg G P i ≤ deg G S i := by
    linarith [degree_split G h i, deg_nonneg G (S \ P) i]
  have hw : ∀ i ∈ P, weight G S i ≤ weight G P i := by
    intro i hi
    have h₀ : 0 < deg G P i := by linarith [hp i hi]
    exact one_div_le_one_div_of_le (by positivity) (Real.sqrt_le_sqrt (hdeg i))
  have he : (∑ i ∈ P, deg G (S \ P) i * chargeAt G S P i) =
      2*(form G P (weight G P) (weight G P) - form G P (weight G S) (weight G P)) := by
    unfold form
    rw [← sum_sub_distrib,mul_sum]
    refine sum_congr rfl fun i hi ↦ ?_
    have ho : 0 < deg G P i := by linarith [hp i hi]
    have hn : 0 < deg G S i := ho.trans_le (hdeg i)
    have hh : deg G (S \ P) i = (√(deg G S i)-√(deg G P i)) *
        (√(deg G S i)+√(deg G P i)) := by
      linarith only [degree_split G h i,Real.sq_sqrt ho.le,Real.sq_sqrt hn.le]
    rw [hh]
    unfold chargeAt pathWeight weight
    field_simp
  rw [column G P (S \ P), he]
  linarith only [convex G _ _ hw]

theorem split_lower (h : P ⊆ S) (hp : ∀ i ∈ P, 1 ≤ deg G P i) :
    form G P (weight G P) (weight G P) +
      (∑ v ∈ S \ P, (weight G S v * row G (S \ P) (weight G S) v +
      ∑ i ∈ nbr G P v, (2 * weight G S v * weight G S i - chargeAt G S P i)))
      ≤ 2 * randic G S := by
  have hn : (∑ v ∈ S \ P, ∑ i ∈ nbr G P v, (2 * weight G S v * weight G S i - chargeAt G S P i)) =
      2 * (∑ v ∈ S \ P, weight G S v * row G P (weight G S) v) -
      ∑ v ∈ S \ P, ∑ i ∈ nbr G P v, chargeAt G S P i := by
    unfold row
    simp_rw [sum_sub_distrib, ← mul_sum, mul_assoc]
    rw [← mul_sum]
  rw [sum_add_distrib,hn,randic]
  have hs := split_form G h (weight G S)
  have hl := path_loss G h hp
  unfold form at hs hl
  unfold form
  linarith

end
end DiameterGap
