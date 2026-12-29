import Cazenave.HubIndex
import Cazenave.HubSpectral

namespace RankBounds
open SimpleGraph Finset DiameterQuestion
open scoped Classical
noncomputable section

variable {k : ℕ}

private def weight : Vtx 2 k → ℝ
  | .inr (.inr _) => 10
  | _ => 1

private theorem positive (v : Vtx 2 k) : 0 < weight v := by
  rcases v with a | (a|j) <;> norm_num [weight]

variable [NeZero k]

theorem mu_upper (hk : 100 ≤ k) : mu (hub 2 k) ≤ 11/5 * k + 2 := by
  apply lap_upper _ weight positive
  have h : (100:ℝ) ≤ k := by exact_mod_cast hk
  rintro (⟨i,a⟩ | (⟨i,a⟩ | j))
  · apply (x_cover i a _ (fun v => add_nonneg (positive _).le (positive v).le)).trans
    simp [weight,y,z]
    linarith
  · apply (y_cover i a _ (fun v => add_nonneg (positive _).le (positive v).le)).trans
    simp [weight,x]
    linarith
  · apply (z_cover j _ (fun v => add_nonneg (positive _).le (positive v).le)).trans
    simp [weight,x]
    linarith

/-- The gap grows at least linearly even though the rank stays at most six. -/
theorem gap_lower (hk : 100 ≤ k) :
    (4:ℝ)/5 * k - 8 ≤ index (hub 2 k) - mu (hub 2 k) := by
  have r : 3*(k:ℝ) - 6 ≤ index (hub 2 k) := by
    apply le_trans _ (index_lower (by omega))
    rw [le_div_iff₀ (by positivity)]
    push_cast
    nlinarith
  linarith [mu_upper hk]

theorem first : FirstPair (hub 2 100) := by
  have hq : ((hub 2 100).adjMatrix ℝ).rank ≤ 6 := rank_le
  have hr : (((hub 2 100).adjMatrix ℝ).rank:ℝ) ≤ 6 := by exact_mod_cast hq
  have he := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) hq
  have hl := gap_lower (k:=100) (by decide)
  norm_num at hl he
  refine ⟨metric.1, by simp [Vtx,Block], ?_, ?_⟩
  · linarith only [pow_le_pow_left₀ (Nat.cast_nonneg _) hr 2,hl]
  · linarith

end
end RankBounds
