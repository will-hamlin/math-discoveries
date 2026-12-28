import Cazenave.Answer
import Cazenave.ShortRadius
import Cazenave.LargeDegree
import Cazenave.FiniteDegree
import Cazenave.RadiusLog

/-! The maximum degree estimate and the original spectral inequality. -/
namespace RadiusGap
open SimpleGraph Finset Real DiameterGap RandicGap
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {P : Finset V} {l : V → ℤ}
  {a b v i : V} {D : ℕ}

theorem Frame.log_gain (f : Frame G P l a b) (hd : Degrees G D)
    (hD : 2 ≤ D) (hb : (D:ℝ)-1 ≤ (rest P).card) :
    2*log D < 2*√2-2+increase G P := by
  by_cases h : D ≤ 323
  · obtain ⟨p,hp,he⟩ := finite_log hD h
    exact sufficient (by omega) he ((add_le_add
      (mul_le_mul_of_nonneg_left hb hp.rate_nonneg) le_rfl).trans (f.finite_sum hd hp))
  · apply sufficient (by omega) (tail_log (show 324 ≤ D by omega))
    rw [add_zero]
    exact f.large_sum hd (by omega) hb

variable [Nontrivial V] [DecidableRel G.Adj]

theorem radius_degree (hc : G.Connected) {r : ℕ} (hw : Wide G r) :
    (r:ℝ) + log (G.maxDegree:ℝ) < 1 + randic G univ := by
  by_cases h : r ≤ 2
  · exact short hc hw h
  have hr : 3 ≤ r := by omega
  obtain ⟨P,l,a,b,f,hP⟩ := frame hc hw hr
  have hd : Degrees G G.maxDegree := ⟨min_one G hc,max_bound G⟩
  have hn := order_bound hc hw (by omega)
  have hcard : (rest P).card = Fintype.card V - P.card := by
    rw [rest,card_sdiff_of_subset (subset_univ P),card_univ]
  have hb : (G.maxDegree:ℝ)-1 ≤ (rest P).card := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (show G.maxDegree ≤ (rest P).card+1 by omega)
  have hgain := f.log_gain hd (max_two hc hw (by omega)) hb
  have he : (P.card:ℝ) + 1 = 2*(r:ℝ) := by
    exact_mod_cast (show P.card + 1 = 2*r by omega)
  unfold increase at hgain
  linarith only [hgain,he]

theorem answered {W : Type*} [Fintype W] [DecidableEq W] [Nontrivial W]
    (H : SimpleGraph W) [DecidableRel H.Adj] : RadiusQuestion.Statement H := by
  intro hc
  rw [rho_eq_largest,index_eq_randic]
  have hp := largest_pos H hc
  exact ⟨hp,add_le_add le_rfl (Real.log_le_log hp (largest_le H)),radius_degree hc (wide hc)⟩

#print axioms radius_degree
#print axioms answered
end
end RadiusGap
