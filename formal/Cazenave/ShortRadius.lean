import Cazenave.RadiusOrder
import Cazenave.Bound
import Cazenave.Induction
import Cazenave.Connectivity
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Short radii use only the baseline and nonstar estimates. -/
namespace RadiusGap
open SimpleGraph Real Finset RandicGap DiameterGap
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

private theorem log_two : log 2 < (7:ℝ)/10 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  apply lt_of_lt_of_le _ (Real.sum_le_exp_of_nonneg (by norm_num) 5)
  norm_num [sum_range_succ,Nat.factorial]

theorem root_log {d : ℝ} (hd : 0 < d) : log d + 3/5 < √d := by
  have ht := Real.sqrt_pos.mpr hd
  have h := Real.log_le_sub_one_of_pos (show 0 < √d/2 by positivity)
  rw [Real.log_div ht.ne' (by norm_num),Real.log_sqrt hd.le] at h
  linarith only [h,log_two]

theorem plus_one {s d : ℝ} (hd : 0 < d) (hs : d+1 ≤ s) : √d + 2/5 < RandicGap.h s := by
  have hs0 : 0 < s := by linarith
  have h1 : 1 ≤ √s := by rw [Real.le_sqrt (by norm_num) hs0.le]; linarith
  have h2 : 1/2 ≤ (√s - √d)*√s := by
    linarith only [hs,Real.sq_sqrt hs0.le,Real.sq_sqrt hd.le,sq_nonneg (√s-√d)]
  unfold RandicGap.h
  rw [lt_sub_iff_add_lt,add_comm (√d+2/5),← lt_sub_iff_add_lt,div_lt_iff₀ (by positivity)]
  linarith only [h1,h2,rootTwo.1]

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {r : ℕ}

omit [Fintype V] in
theorem off_center (hc : G.Connected) (hw : Wide G r) (hr : 2 ≤ r) (z : V) :
    ∃ v w, v ≠ z ∧ w ≠ z ∧ G.Adj v w := by
  obtain ⟨y,hy⟩ := hw z
  obtain ⟨p,hp,_⟩ := geodesic hc z y
  have e : G.Adj (p 1) (p 2) := (hp.links hc (by omega) (by omega)).mpr (by omega)
  have nz (i : ℕ) (hi : 0 < i) (hiy : i ≤ G.dist z y) : p i ≠ z := by
    intro he
    have := hp.level i hiy
    rw [he,dist_self] at this
    omega
  exact ⟨_,_,nz 1 (by omega) (by omega),nz 2 (by omega) (by omega),e⟩

theorem nonstar_of_wide (hc : G.Connected) (hw : Wide G r) (hr : 2 ≤ r) :
    Nonstar G univ := by
  intro z _
  obtain ⟨v,w,hv,hw',he⟩ := off_center hc hw hr z
  exact ⟨v,mem_univ _,w,mem_univ _,hv,hw',he⟩

variable [Nontrivial V] [DecidableRel G.Adj]

omit [Nontrivial V] in
theorem max_two (hc : G.Connected) (hw : Wide G r) (hr : 2 ≤ r) : 2 ≤ G.maxDegree := by
  obtain ⟨z⟩ := hc.nonempty
  obtain ⟨y,hy⟩ := hw z
  obtain ⟨p,hp⟩ := hc.exists_walk_length_eq_dist z y
  have h := (two_neighbors p hc hp (by omega)).trans (max_bound G _)
  exact_mod_cast h

theorem short (hc : G.Connected) (hw : Wide G r) (hr : r ≤ 2) :
    (r:ℝ) + log (G.maxDegree:ℝ) < 1 + randic G univ := by
  obtain ⟨v⟩ := hc.nonempty
  have hp : (0:ℝ) < G.maxDegree := by linarith only [max_bound G v,min_one G hc v]
  have hl := root_log hp
  by_cases h : r ≤ 1
  · have hh : (r:ℝ) ≤ 1 := by exact_mod_cast h
    linarith only [hh,hl,root_degree G hc]
  have h2 : 2 ≤ r := by omega
  have hn := order_bound hc hw h2
  have hd := max_two hc hw h2
  have hs : G.maxDegree+2 ≤ (univ : Finset V).card := by rw [card_univ]; omega
  have h' : (G.maxDegree:ℝ)+1 ≤ ((univ : Finset V).card:ℝ)-1 := by
    have he : (G.maxDegree:ℝ)+2 ≤ (univ : Finset V).card := by exact_mod_cast hs
    linarith
  have he := sharp_nonstar (by omega : 3 ≤ (univ : Finset V).card) (linked hc)
    (nonstar_of_wide hc hw h2)
  have hr' : (r:ℝ) ≤ 2 := by exact_mod_cast hr
  linarith only [hr',he,hl,plus_one hp h']

#print axioms short
end
end RadiusGap
