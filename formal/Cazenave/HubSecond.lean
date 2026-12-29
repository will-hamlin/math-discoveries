import Cazenave.HubIndex
import Cazenave.RankBoundsQuestion
import Cazenave.Answer

namespace RankBounds
open SimpleGraph Finset DiameterQuestion Real
open scoped Classical
noncomputable section

private theorem power_bound {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 384) :
    t ^ Real.sqrt 2 < 5400 := by
  have he : Real.sqrt 2 ≤ (10:ℝ)/7 := by
    apply Real.sqrt_le_iff.mpr
    norm_num
  calc
    _ ≤ (384:ℝ) ^ Real.sqrt 2 := Real.rpow_le_rpow ht hu (by positivity)
    _ ≤ (384:ℝ) ^ ((10:ℝ)/7) := Real.rpow_le_rpow_of_exponent_le (by norm_num) he
    _ < 5400 := by
      by_contra! h
      have bad := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 5400) h 7
      rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 384),
          show (10:ℝ)/7 * (↑(7:ℕ):ℝ) = ↑(10:ℕ) by norm_num,
          Real.rpow_natCast] at bad
      norm_num at bad

/-- One graph violates both the fractional-power and diameter bounds. -/
theorem second : SecondPair (hub 63 128) := by
  let G := hub 63 128
  have hc : G.Connected := metric.1
  have hd : (G.diam:ℝ) ≤ 6 := by exact_mod_cast (metric (s:=63) (k:=128)).2
  have hi : 5400 < index G := by
    apply lt_of_lt_of_le _ (index_lower (by decide))
    norm_num
  have hq : ((G.adjMatrix ℝ).rank:ℝ) ≤ 128 := by
    exact_mod_cast (show (G.adjMatrix ℝ).rank ≤ 128 from rank_le)
  have hr : rho G ≤ 256 := by
    rw [DiameterGap.rho_eq_largest]
    apply (DiameterGap.largest_le G).trans
    exact_mod_cast (degree_bound (s:=63) (k:=128) (by decide))
  have hp : 0 < rho G := (DiameterGap.answered G hc).1
  have hn : 0 ≤ ((G.adjMatrix ℝ).rank:ℝ) + rho G := add_nonneg (Nat.cast_nonneg _) hp.le
  have hu : ((G.adjMatrix ℝ).rank:ℝ) + rho G ≤ 384 := by linarith only [hq,hr]
  exact ⟨hc,(power_bound hn hu).trans hi,
    (mul_le_mul hd hu hn (by norm_num)).trans_lt (lt_trans (by norm_num) hi)⟩

end
end RankBounds
