import Ranks

/-! Convert the deficit into a weighted lower bound. The constant error
from the shift is uniform both in k and in the cut-off N. -/

namespace Chomp.Scale
open Finset
open scoped Classical
noncomputable section

variable {k q N : ℕ}

variable {b c : ℚ}

private theorem shift (z u : ℚ) (zp : 0 < z) (up : 0 ≤ u) :
    1 / z - u / (z*z) ≤ 1 / (z+u) := by
  field_simp
  nlinarith [sq_nonneg u]

private theorem error (hk : 0 < k) (sl : Slope c b) (q : ℕ) {u : ℚ} (nu : 0 ≤ u) :
    u / ((b * height k (D q)) * (b * height k (D q))) ≤
      7 * u * w k q := by
  have h := hpos hk q
  have d := hpos hk (D q)
  have bp := sl.2.2.1
  have l : height k q + 1 ≤ height k (D q) := by
    rw [← hsucc]
    exact hmono (diagonal_gt q)
  have bound : height k q * (height k q+1) ≤
      7 * ((b * height k (D q)) * (b * height k (D q))) := by
    calc
      _ ≤ height k (D q) * height k (D q) :=
        mul_le_mul (by linarith) l (by positivity) d.le
      _ ≤ _ := by
        have z : 1 ≤ 7*b*b := sl.2.2.2.1
        nlinarith only [mul_le_mul_of_nonneg_right z (sq_nonneg (height k (D q)))]
  rw [formula hk]
  field_simp
  nlinarith only [bound, mul_le_mul_of_nonneg_right bound nu]

theorem tail_cost (hk : 0 < k) (sl : Slope c b) (q : ℕ) :
    mass k (D q) / b - 7 * (k + ((reversedAt c k q).card:ℚ) + delta c k q) * w k q ≤
      mass k (q-(incoming q).card) := by
  have bp := sl.2.2.1
  have d := hpos hk (D q)
  have un : 0 ≤ (k + ((reversedAt c k q).card:ℚ) + delta c k q) :=
    add_nonneg (by positivity) (dnn _ _ _)
  unfold mass
  rw [show 1 / height k (D q) / b = 1 / (b * height k (D q)) by field_simp]
  exact (sub_le_sub (le_refl _) (error hk sl q un)).trans
    ((shift _ _ (by positivity) un).trans
      (one_div_le_one_div_of_le (hpos hk _) (deficit sl k q)))

theorem in_weight (hk : 0 < k) (sl : Slope c b) (q : ℕ) :
    mass k (D q) / b - 7 * (k + ((reversedAt c k q).card:ℚ) + delta c k q) * w k q - mass k q ≤
      ∑ t ∈ incoming q, w k t := by
  refine (sub_le_sub (tail_cost hk sl q) (le_refl _)).trans ?_
  rw [← telescope (Nat.sub_le _ _)]
  apply sum_ordered
  · rw [Nat.card_Ico]
    have := ile q
    omega
  intro i hi j hj
  have a := mem_Ico.mp (mem_sdiff.mp hi).1
  have b := (mem_sdiff.mp hj).2
  have c := (mem_incoming.mp (mem_sdiff.mp hj).1).1
  rw [mem_Ico] at b
  exact wanti hk (by omega)

theorem group_by_target (k N : ℕ) :
    sources k (edges N) = ∑ q ∈ range N, ∑ t ∈ incoming q, w k t := by
  have h : ∀ e ∈ edges N, e.2 ∈ range N := fun e he => mem_range.mpr (edge_iff.mp he).1
  unfold sources
  rw [← sum_fiberwise_of_maps_to h (fun e => w k e.1)]
  apply sum_congr rfl
  intro q hq
  let group := (edges N).filter (fun e => e.2 = q)
  have eq : group.image Prod.fst = incoming q := by
    ext t
    constructor
    · intro a
      obtain ⟨e,he,rfl⟩ := mem_image.mp a
      have he' := (mem_filter.mp he).1
      have hq' := (mem_filter.mp he).2
      rw [← hq']
      exact mem_incoming.mpr (edge_iff.mp he').2
    · intro a
      exact mem_image.mpr ⟨(t,q), mem_filter.mpr
        ⟨edge_iff.mpr ⟨mem_range.mp hq,mem_incoming.mp a⟩,rfl⟩, rfl⟩
  have inj : Set.InjOn (@Prod.fst ℕ ℕ) ↑group := by
    intro e he u hu eq
    exact Prod.ext eq ((mem_filter.mp he).2.trans (mem_filter.mp hu).2.symm)
  rw [← eq, sum_image inj]

theorem pressure (hk : 0 < k) (sl : Slope c b) (N : ℕ) :
    X k N / b - L k N - 7 - 14 * E c k N ≤ sources k (edges N) := by
  have h := sum_le_sum (s := range N) (fun q _ => in_weight hk sl q)
  rw [sum_sub_distrib, sum_sub_distrib, ← sum_div, ← group_by_target] at h
  simp only [mul_assoc, add_mul, sum_add_distrib, ←mul_sum] at h
  have rv := reversed_total hk c N
  unfold X L E at *
  linarith only [h, mass_budget hk N,rv]

end
end Chomp.Scale
