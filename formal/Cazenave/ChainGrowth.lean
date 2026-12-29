import Cazenave.ChainSpectral
import Cazenave.ChainRank
import Cazenave.ChainIndex
import Cazenave.RankReplacement
import Cazenave.RankOptimal

/-! Let block size tend to infinity with the number of blocks fixed.
A single square block size works for the two spectral bounds at once. -/
namespace RankBounds
open DiameterQuestion SimpleGraph Real
open scoped Classical RankBounds.Chain
noncomputable section

theorem mu_nonneg {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : 0 ≤ mu G := by
  obtain ⟨i⟩ := (inferInstance : Nonempty V)
  have h := lap_test G _ (unit_col (norm_herm G) i)
  exact h.1.trans h.2

namespace Chain

private theorem growth {s a b : ℝ} (ha : 0 ≤ a) (h : a < s/2)
    (hb : b < s) (M : ℝ) : ∃ k : ℕ, 0 < k ∧
    M < s * (k-2:ℝ) - a * (2*(k:ℝ)+2+2*√(k:ℝ)) ∧
    M < s * (k-2:ℝ) - b * (k+4:ℝ) := by
  have hs : 0 < s := by linarith
  have pa : 0 < s-2*a := by linarith
  have pb : 0 < s-b := by linarith
  let r := |M| + 6*s
  obtain ⟨n,hn⟩ := exists_nat_gt (max 1 (max (r/(s-2*a)) (r/(s-b))))
  obtain ⟨hn',gt,gu⟩ := (show 1 < (n:ℝ) ∧ r/(s-2*a) < n ∧ r/(s-b) < n by
    simpa only [max_lt_iff] using hn)
  have hp : 0 < (n:ℝ) := by linarith
  have la := mul_lt_mul_of_pos_right ((div_lt_iff₀ pa).mp gt) hp
  have lb := mul_lt_mul_of_pos_right ((div_lt_iff₀ pb).mp gu) hp
  have norm : M ≤ |M| * n := (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hn'.le)
  have more := le_mul_of_one_le_right hs.le hn'.le
  have ka : 0 < n := by exact_mod_cast hp
  refine ⟨n^2,by positivity,?_⟩
  rw [Nat.cast_pow,Real.sqrt_sq hp.le]
  dsimp only [r] at la lb
  constructor
  · linarith only [la,norm,more,hs,h,mul_lt_mul_of_pos_right h hp]
  · linarith only [lb,norm,more,hb]

variable {s t : ℕ}

theorem big_gaps (ht : t ≤ 1) {a b : ℝ}
    (ha : a < ((s:ℝ)+1) / 2) (hb : b < (s:ℝ)+1) (M : ℝ) :
    ∃ (k : ℕ) (_ : NeZero k),
      M < index (graph s k t) - a * mu (graph s k t) ∧
      M < index (graph s k t) - b * rho (graph s k t) := by
  have h1 := max_lt ha (show (0:ℝ) < ((s:ℝ)+1)/2 by positivity)
  have h2 := max_lt hb (show (0:ℝ) < (s:ℝ)+1 by positivity)
  obtain ⟨k,hk,lap,adj⟩ := growth (le_max_right a 0) h1 h2 M
  let _ : NeZero k := ⟨hk.ne'⟩
  have c : (graph s k t).Connected := connected
  have ll := mul_le_mul (le_max_left a 0) (mu_upper (s:=s) ht)
    (mu_nonneg (graph s k t)) (le_max_right _ _)
  have aa := mul_le_mul (le_max_left b 0) (rho_upper (s:=s) ht)
    (DiameterGap.answered (graph s k t) c).1.le (le_max_right _ _)
  exact ⟨k,inferInstance,lap.trans_le (sub_le_sub (index_estimate ht hk) ll),
    adj.trans_le (sub_le_sub (index_estimate ht hk) aa)⟩

end Chain

theorem sharp_at_each_rank : SharpAtEachRank := by
  intro q hq a b ha hb M
  let s := q/2-1
  let t := q%2
  have hs : (s:ℝ)+1 = ((q/2:ℕ):ℝ) := by
    exact_mod_cast (show s+1 = q/2 by dsimp [s]; omega)
  have ht : t ≤ 1 := by dsimp [t]; omega
  rw [← hs] at ha hb
  obtain ⟨k,hk,lap,adj⟩ := Chain.big_gaps ht ha hb M
  refine ⟨Chain.Vertex s k t,inferInstance,inferInstance,inferInstance,
    Chain.graph s k t,inferInstance,Chain.connected,?_,lap,adj⟩
  rw [Chain.rank_exact ht]
  dsimp [s,t]
  omega

theorem gap_threshold : GapThreshold := by
  intro q
  constructor
  · rintro ⟨M,h⟩
    by_contra! hq
    have six : (3:ℝ) ≤ ((q/2:ℕ):ℝ) := by exact_mod_cast (show 3 ≤ q/2 by omega)
    obtain ⟨V,ft,de,nt,G,da,c,r,big,_⟩ :=
      sharp_at_each_rank q (by omega) 1 0 (by linarith) (by linarith) M
    rw [one_mul] at big
    exact (h G c r).not_gt big
  · intro hq
    refine ⟨0,?_⟩
    intro V ft de nt G da c r
    have h := lap_bound G c
    rw [r] at h
    have two : ((q/2:ℕ):ℝ) ≤ 2 := by exact_mod_cast (show q/2 ≤ 2 by omega)
    linarith [mul_le_mul_of_nonneg_right two (mu_nonneg G)]

end
end RankBounds
