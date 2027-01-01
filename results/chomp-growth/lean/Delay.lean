import Match

/-! Lower bound on the same change in weight. Distinct later dates are
no cheaper in total delay than the next e consecutive dates. -/

namespace Chomp.Scale
open Finset
open scoped Classical
noncomputable section

variable {N k t : ℕ}

private theorem algebra (x e : ℚ) (xp : 0 < x) (ep : 0 ≤ e) :
    19 * (e * (1 / (x * (x+1)))) - 1/x ≤
      100 * (e * (1 / (x * (x+1))) - (1/(x+1) - 1/(x+1+e))) := by
  field_simp
  nlinarith [sq_nonneg (9 * e - x)]

theorem sum_future (hk : 0 < k) (a : Finset ℕ) (h : ∀ q ∈ a, t < q) :
    19 * (a.card * w k t) - mass k t ≤
      100 * (a.card * w k t - ∑ q ∈ a, w k q) := by
  have near : (∑ q ∈ a, w k q) ≤
      ∑ q ∈ Ico (t+1) (t+1+a.card), w k q := by
    apply sum_ordered
    · rw [Nat.card_Ico]
      omega
    intro i il j jl
    obtain ⟨ia,ii⟩ := mem_sdiff.mp il
    have hi := h i ia
    rw [mem_Ico] at ii
    have jj := mem_Ico.mp (mem_sdiff.mp jl).1
    exact wanti hk (by omega)
  rw [telescope (by omega)] at near
  have exact_bound : 19 * (a.card * w k t) - mass k t ≤
      100 * (a.card * w k t - (mass k (t+1) - mass k (t+1+a.card))) := by
    rw [formula hk]
    unfold mass
    rw [hsucc, show height k (t+1+a.card) = height k t + 1 + a.card by
      unfold height; push_cast; ring]
    exact algebra _ _ (hpos hk t) (by positivity)
  linarith only [near,exact_bound]

theorem change_at (hk : 0 < k) (N t : ℕ) :
    let group := (short N).filter (fun e => e.1 = t)
    19 * sources k group - mass k t ≤ 100 * (sources k group - targets k group) := by
  intro group
  let qs := group.image Prod.snd
  have inj : Set.InjOn (@Prod.snd ℕ ℕ) ↑group := by
    intro e he u hu eq
    exact Prod.ext ((mem_filter.mp he).2.trans (mem_filter.mp hu).2.symm) eq
  have fut : ∀ q ∈ qs, t < q := by
    intro q h
    obtain ⟨e, he, rfl⟩ := mem_image.mp h
    obtain ⟨hs, eq⟩ := mem_filter.mp he
    have := (info (mem_filter.mp hs).1).2.1
    omega
  have ss : sources k group = qs.card * w k t := by
    unfold sources qs
    rw [card_image_of_injOn inj, ← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl (fun _ he => congrArg (w k) (mem_filter.mp he).2)
  have tt : targets k group = ∑ q ∈ qs, w k q := by
    unfold qs
    rw [sum_image inj]
    rfl
  rw [ss,tt]
  exact sum_future hk qs fut

theorem lag_lower (hk : 0 < k) (N : ℕ) :
    19 * sources k (short N) - L k N ≤
      100 * (sources k (short N) - targets k (short N)) := by
  have h : ∀ e ∈ short N, e.1 ∈ range N := by
    intro e he
    obtain ⟨u,l,_⟩ := info (mem_filter.mp he).1
    exact mem_range.mpr (by omega)
  have sum := sum_le_sum (s := range N) (fun t _ => change_at hk N t)
  simp only [sources,targets,sum_sub_distrib,← mul_sum,
    sum_fiberwise_of_maps_to h] at sum
  exact sum

end
end Chomp.Scale
