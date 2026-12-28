import Cazenave.Geodesic
import Cazenave.RadiusQuestion

/-! The only distance information needed for the two path constructions. -/
namespace RadiusGap
open SimpleGraph Finset
open scoped Classical
noncomputable section

variable {V : Type*} {G : SimpleGraph V} {c : V} {p : ℕ → V} {r i j : ℕ}

structure Ray (G : SimpleGraph V) (c : V) (p : ℕ → V) (r : ℕ) : Prop where
  start : p 0 = c
  level : ∀ i ≤ r, G.dist c (p i) = i
  along : ∀ i j, i ≤ j → j ≤ r → G.dist (p i) (p j) ≤ j-i

theorem Ray.distance (h : Ray G c p r) (hi : i ≤ r) (hj : j ≤ r) :
    G.dist (p i) (p j) ≤ i-j+(j-i) := by
  rcases le_total i j with he|he
  · exact (h.along i j he hj).trans (by omega)
  · rw [SimpleGraph.dist_comm]
    exact (h.along j i he hi).trans (by omega)

theorem Ray.inject (h : Ray G c p r) (hi : i ≤ r) (hj : j ≤ r) (e : p i = p j) : i = j := by
  rw [← h.level i hi,← h.level j hj,e]

theorem Ray.links (h : Ray G c p r) (hc : G.Connected) (hi : i ≤ r) (hj : j ≤ r) :
    G.Adj (p i) (p j) ↔ i = j+1 ∨ j = i+1 := by
  constructor
  · intro e
    have hd := e.diff_dist_adj (u:=c)
    rw [h.level i hi,h.level j hj] at hd
    have hn : i ≠ j := fun he ↦ e.ne (congrArg p he)
    omega
  · intro he
    have h0 : G.dist (p i) (p j) ≠ 0 := by
      intro hx
      have := h.inject hi hj (hc.dist_eq_zero_iff.mp hx)
      omega
    have h1 := h.distance hi hj
    exact dist_eq_one_iff_adj.mp (by omega)

theorem geodesic (hc : G.Connected) (x y : V) :
    ∃ p : ℕ → V, Ray G x p (G.dist x y) ∧ p (G.dist x y) = y := by
  obtain ⟨w,hw⟩ := hc.exists_walk_length_eq_dist x y
  refine ⟨w.getVert, ⟨w.getVert_zero,?_,?_⟩,?_⟩
  · intro i hi
    exact DiameterGap.level_vertex w hc hw (by omega)
  · intro i j hij hj
    induction j, hij using Nat.le_induction with
    | base => simp
    | succ j h ih =>
      have ha : G.dist (w.getVert j) (w.getVert (j+1)) = 1 :=
        dist_eq_one_iff_adj.mpr (w.adj_getVert_succ (by omega))
      apply le_trans (hc.dist_triangle (v:=w.getVert j))
      have := ih (by omega)
      omega
  · rw [← hw,w.getVert_length]

theorem Ray.shorten {n : ℕ} (hp : Ray G c p n) (hr : r ≤ n) : Ray G c p r :=
  ⟨hp.start,fun k hk ↦ hp.level k (hk.trans hr),
    fun a b hab hb ↦ hp.along a b hab (hb.trans hr)⟩

variable [Fintype V]

def Wide (G : SimpleGraph V) (r : ℕ) := ∀ x, ∃ y, r ≤ G.dist x y

theorem wide (hc : G.Connected) : Wide G G.radius.toNat := by
  let _ := hc.nonempty
  intro x
  obtain ⟨y,he⟩ := exists_edist_eq_eccent_of_finite (G:=G) x
  have h : G.radius ≤ G.edist x y := he.symm ▸ radius_le_eccent
  rw [← ENat.natCast_toNat (radius_ne_top_iff.mpr hc),← (hc x y).coe_dist_eq_edist] at h
  exact ⟨y,ENat.natCast_le_natCast.mp h⟩

/-- Minimizing the number of distant vertices suffices. No deletion or eccentricity
uniqueness hypothesis is needed, even when every center has multiple farthest vertices. -/
theorem two_rays (hc : G.Connected) (hw : Wide G r) (hr : 3 ≤ r) :
    ∃ (c : V) (p q : ℕ → V) (s : ℕ), Ray G c p r ∧ Ray G c q s ∧ s < r ∧
      r ≤ G.dist (p 2) (q s) := by
  let _ := hc.nonempty
  let far := fun x ↦ univ.filter (fun y ↦ r ≤ G.dist x y)
  have hf (x y) : y ∈ far x ↔ r ≤ G.dist x y := by simp [far]
  obtain ⟨c,_,hm⟩ := exists_min_image univ (fun x ↦ (far x).card) univ_nonempty
  obtain ⟨v,hv⟩ := hw c
  obtain ⟨p,hp,_⟩ := geodesic hc c v
  have h := hp.shorten hv
  have h0 : p r ∈ far c := (hf ..).mpr (h.level r le_rfl).ge
  have h1 : p r ∉ far (p 2) := by
    rw [hf]
    have := h.along 2 r (by omega) le_rfl
    omega
  have hn : ¬far (p 2) ⊆ far c := by
    intro he
    have ht := card_lt_card ((ssubset_iff_of_subset he).mpr ⟨p r,h0,h1⟩)
    exact (not_lt.mpr (hm (p 2) (mem_univ _))) ht
  obtain ⟨w,hw1,hw2⟩ := not_subset.mp hn
  obtain ⟨q,hq,he⟩ := geodesic hc c w
  refine ⟨c,p,q,G.dist c w,h,hq,lt_of_not_ge (fun e ↦ hw2 ((hf ..).mpr e)),?_⟩
  rw [he]
  exact (hf ..).mp hw1

#print axioms two_rays
end
end RadiusGap
