import Cazenave.ChainGrowth

/-! Choosing k = q works simultaneously for the even and odd cases.
The deficit from the quadratic bound is at most linear in the rank. -/
namespace RankBounds
open DiameterQuestion SimpleGraph
open scoped Classical RankBounds.Chain
noncomputable section

theorem quadratic_deficit (q : ℕ) (hq : 2 ≤ q) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Nontrivial V)
      (G : SimpleGraph V) (_ : DecidableRel G.Adj), G.Connected ∧
      (G.adjMatrix ℝ).rank = q ∧ ((q:ℝ) + rho G)^2/8 - 4*q ≤ index G := by
  let s := q/2-1
  let t := q%2
  let _ : NeZero q := ⟨by omega⟩
  have ht : t ≤ 1 := by dsimp [t]; omega
  have g : 2*(s+1)+t = q := by dsimp [s,t]; omega
  let G := Chain.graph s q t
  have hc : G.Connected := Chain.connected
  refine ⟨Chain.Vertex s q t,inferInstance,inferInstance,inferInstance,G,inferInstance,
    hc,(Chain.rank_exact ht).trans g,?_⟩
  have hr : 0 < rho G := (DiameterGap.answered G hc).1
  have high : (q:ℝ)+rho G ≤ 2*q+4 := by
    have h : rho G ≤ (q:ℝ)+4 := Chain.rho_upper ht
    linarith
  have mul := pow_le_pow_left₀ (by positivity) high 2
  have bound : (q:ℝ) ≤ 2*((s:ℝ)+1)+1 := by exact_mod_cast (show q ≤ 2*(s+1)+1 by omega)
  have two : (2:ℝ) ≤ q := by exact_mod_cast hq
  have extra := mul_le_mul_of_nonneg_right bound (sub_nonneg.mpr two)
  apply le_trans _ (Chain.index_estimate ht (by omega))
  linarith only [mul,two,extra]

theorem sharp_quadratic : SharpQuadratic := by
  intro c hc
  have d : 0 < 1/8-c := by linarith
  obtain ⟨n,hn⟩ := exists_nat_gt (4/(1/8-c))
  refine ⟨max n 2,?_⟩
  intro q hq
  obtain ⟨l,g⟩ := max_le_iff.mp hq
  obtain ⟨V,ft,de,nt,G,da,h,r,near⟩ := quadratic_deficit q g
  refine ⟨V,ft,de,nt,G,da,h,r,?_⟩
  have pos : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hr := (DiameterGap.answered G h).1
  have bigger := (div_lt_iff₀ d).mp (hn.trans_le (Nat.cast_le.mpr l))
  have sqr := pow_le_pow_left₀ pos.le (le_add_of_nonneg_right hr.le) 2
  linarith only [near,mul_lt_mul_of_pos_right bigger pos,mul_le_mul_of_nonneg_left sqr d.le]

end
end RankBounds
