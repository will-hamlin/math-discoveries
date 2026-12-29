import Cazenave.RankRegular
import Cazenave.RankBipartite

/-! Exact equality cases for the three replacement bounds. -/
namespace RankBounds
open SimpleGraph DiameterQuestion Real
noncomputable section

theorem lap_equality : LapEquality := by
  intro V _ _ _ G _ hc
  constructor
  · intro h
    obtain ⟨p,hmu⟩ := lap_structure G hc h
    have two := two_parts G hc
    rw [rank_parts G hc p,hmu] at h
    have half := half_order G hc
    have pos : 0 < (Fintype.card V:ℝ) := by exact_mod_cast Fintype.card_pos
    have le : (((parts G).card / 2 : ℕ) : ℝ) ≤ (1:ℝ) := by
      apply le_of_mul_le_mul_right _ pos
      linarith only [h,half]
    have small : (parts G).card / 2 ≤ 1 := by exact_mod_cast le
    have e : (parts G).card / 2 = 1 := by omega
    rw [e,Nat.cast_one,one_mul] at h
    exact ⟨p,(regular_iff G hc).mp (by linarith only [h]),by omega⟩
  · rintro ⟨p,r,t⟩
    refine le_antisymm (lap_bound G hc) ?_
    rw [rank_parts G hc p,show (parts G).card / 2 = 1 by omega,Nat.cast_one,one_mul]
    linarith only [mu_order G,(regular_iff G hc).mpr r]

theorem adj_equality : AdjEquality := by
  intro V _ _ _ G _ hc
  refine ⟨adj_structure G hc,?_⟩
  rintro ⟨p,t⟩
  obtain ⟨a,b⟩ := bip_values G hc p t
  rw [rank_parts G hc p,t,a,b]
  norm_num

theorem quadratic_equality : QuadraticEquality := by
  intro V _ _ _ G _ hc
  constructor
  · intro h
    have b := (corrected G hc).2.2.1
    have e : ((G.adjMatrix ℝ).rank:ℝ) = rho G := by
      apply sub_eq_zero.mp
      apply sq_eq_zero_iff.mp
      nlinarith only [h,b,sq_nonneg (((G.adjMatrix ℝ).rank:ℝ) - rho G)]
    have half : 2 * (((G.adjMatrix ℝ).rank / 2 : ℕ) : ℝ) ≤ ((G.adjMatrix ℝ).rank:ℝ) := by
      exact_mod_cast (show 2 * ((G.adjMatrix ℝ).rank / 2) ≤ (G.adjMatrix ℝ).rank by omega)
    have a : index G = (((G.adjMatrix ℝ).rank / 2 : ℕ) : ℝ) * rho G := by
      apply le_antisymm (adj_bound G hc)
      have hl := mul_le_mul_of_nonneg_right half (DiameterGap.answered G hc).1.le
      rw [e] at hl h
      nlinarith only [h,hl]
    obtain ⟨p,t⟩ := adj_structure G hc a
    refine ⟨p,t,?_⟩
    rw [rank_parts G hc p,t,(bip_values G hc p t).2] at e
    have f := congrArg (fun z : ℝ => z^2) e
    simp only [Real.sq_sqrt (Nat.cast_nonneg _)] at f
    norm_num at f
    exact_mod_cast f.symm
  · rintro ⟨p,t,c⟩
    obtain ⟨a,b⟩ := bip_values G hc p t
    rw [rank_parts G hc p,t,a,b,c]
    norm_num
    rw [show (4:ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num)]
    norm_num

end
end RankBounds
