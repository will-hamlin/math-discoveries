import Cazenave.SmallInside

/-! Aggregate the row estimates and remove the dependence on the number
of path vertices receiving a charge. -/
namespace RadiusGap
open SimpleGraph Finset Real DiameterGap RandicGap Grid
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {P : Finset V} {l : V → ℤ}
  {a b v i : V} {D : ℕ} {p : Price}

namespace Frame
variable (f : Frame G P l a b)
include f

theorem finite_row (hd : Degrees G D) (hp : Valid p D) (hv : v ∈ rest P) :
    (unit p.q:ℝ) + surplus G P a b p v ≤
      deg G (rest P) v * reserve G D v +
      √D * (∑ i ∈ nbr G P v, edgeGain G P v i) +
      ∑ i ∈ nbr G P v, finiteBill G P l a b p i := by
  have h := sum_le_sum fun i hi ↦ f.local_fit hd hp hv (i:=i) hi
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,sum_add_distrib,sum_add_distrib,
    ← mul_sum,sum_const,nsmul_eq_mul] at h
  have hpv : deg G P v ≤ count G v := by
    change deg G P v ≤ deg G univ v
    rw [off_split G P v]
    exact le_add_of_nonneg_right (deg_nonneg ..)
  have hr := hp.row (hd.positive v) (hd.bound v) (f.hits v) hpv
  have he := hd.reserve_total v
  have hs := congrArg (fun y ↦ y*reserve G D v) (off_split G P v)
  change deg G univ v * _ = (deg G P v + deg G (rest P) v)*_ at hs
  unfold surplus
  have hc : (count G v:ℝ) = deg G univ v := rfl
  rw [hc] at hr
  unfold deg at hr he hs ⊢
  linarith only [hr,he,hs,h]

theorem finite_columns (hp : Valid p D) :
    (∑ v ∈ rest P, ∑ i ∈ nbr G P v, finiteBill G P l a b p i) ≤
      (8*(unit p.A:ℝ) + 2*(unit p.C:ℝ)) * (rest P).card := by
  let g := pop (rest P) l 2
  have h : (∑ i ∈ P, g (l i)) ≤ 10*((rest P).card:ℝ) := by
    apply (f.two_per_level g (pop_nonneg _ _ _) (P.image l) (by rfl)).trans
    unfold g
    linarith only [pop_total (rest P) l (P.image l)]
  apply (f.columns (unit p.A) (unit p.C) _ _ g (unit_nonneg _) (unit_le hp.costs)
    (pop_nonneg _ _ _) (pop_le_card _ _ _) h).trans
  exact le_of_eq (by ring)

theorem finite_sum (hd : Degrees G D) (hp : Valid p D) :
    p.rate * (rest P).card + (unit p.addon:ℝ) ≤ √D * increase G P := by
  have h := sum_le_sum fun v hv ↦ f.finite_row hd hp (v:=v) hv
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,sum_add_distrib,sum_add_distrib,← mul_sum] at h
  have hg := mul_le_mul_of_nonneg_left f.balance (Real.sqrt_nonneg (D:ℝ))
  rw [sum_add_distrib] at hg
  unfold Price.rate
  linarith only [h,hg,f.finite_columns hp,f.surplus_sum hd hp,hd.reserve_inside (rest P)]

#print axioms finite_sum
end Frame
end
end RadiusGap
