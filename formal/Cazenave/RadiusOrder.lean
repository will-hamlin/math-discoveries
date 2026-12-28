import Cazenave.Rays

/-! Count the closed neighborhood of a chosen vertex, a farthest path
and a disjoint suffix. No spanning-tree theorem enters the count. -/
namespace RadiusGap
open SimpleGraph Finset
open scoped Classical
noncomputable section

variable {V : Type*} {G : SimpleGraph V} {c : V} {p : ℕ → V} {r h : ℕ}

private def tail (p : ℕ → V) (a b : ℕ) := (Icc a b).image p

private theorem tail_card (hp : Ray G c p h) (a : ℕ) :
    (tail p a h).card = h+1-a := by
  have hi : Set.InjOn p ↑(Icc a h) :=
    fun _ hi _ hj he ↦ hp.inject (mem_Icc.mp hi).2 (mem_Icc.mp hj).2 he
  rw [tail,card_image_of_injOn hi,Nat.card_Icc]

variable [Fintype V] [DecidableRel G.Adj]

private def star (G : SimpleGraph V) [DecidableRel G.Adj] (c : V) :=
  insert c (G.neighborFinset c)

private theorem star_card (c : V) : (star G c).card = G.degree c + 1 := by
  simp [star]

private theorem separate (hp : Ray G c p h) {a : ℕ} (ha : 2 ≤ a) :
    Disjoint (star G c) (tail p a h) := by
  rw [Finset.disjoint_left]
  intro v hv ht
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
  obtain ⟨h1,h2⟩ := mem_Icc.mp hi
  have hl := hp.level i h2
  rcases mem_insert.mp hv with he | he
  · rw [he,dist_self] at hl
    omega
  · have hu := dist_eq_one_iff_adj.mpr ((G.mem_neighborFinset _ _).mp he)
    omega

omit [Fintype V] [DecidableRel G.Adj] in
private theorem suffix {q : ℕ → V} {i s : ℕ}
    (hc : G.Connected) (hp : Ray G c p h) (hq : Ray G c q s)
    (hh : s ≤ h) (hi : i ≤ h) (hh' : h+1 = i+r) (hr : r ≤ G.dist (p i) (q s)) :
    Disjoint (tail p 2 h) (tail q (s-(r-i)+2) s) := by
  have hl : r ≤ i+s := by
    have h1 : G.dist (p i) (q s) ≤ G.dist (p i) c + G.dist c (q s) := hc.dist_triangle
    rw [SimpleGraph.dist_comm (u:=p i) (v:=c),hp.level i hi,hq.level s le_rfl] at h1
    omega
  rw [Finset.disjoint_left]
  intro v hv hw
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
  obtain ⟨b,hb,he⟩ := mem_image.mp hw
  obtain ⟨_,ha⟩ := mem_Icc.mp ha
  obtain ⟨hlb,hb⟩ := mem_Icc.mp hb
  have e : b = a := by rw [← hq.level b hb,← hp.level a ha,he]
  have h2 : G.dist (p i) (q s) ≤ G.dist (p i) (p a) + G.dist (p a) (q s) :=
    hc.dist_triangle
  have h3 := hp.distance hi ha
  have h4 := hq.along b s hb le_rfl
  rw [he] at h4
  omega

theorem order_at (hc : G.Connected) (hw : Wide G r) (hr : 2 ≤ r) (z : V) :
    2*r + G.degree z ≤ Fintype.card V + 2 := by
  obtain ⟨x,_,hm⟩ := exists_max_image univ (G.dist z) ⟨z,mem_univ _⟩
  let h := G.dist z x
  have hge : r ≤ h := by
    obtain ⟨v,hv⟩ := hw z
    exact hv.trans (hm v (mem_univ _))
  obtain ⟨p,hp,_⟩ := geodesic hc z x
  let U := star G z ∪ tail p 2 h
  have su : U.card = h+G.degree z := by
    unfold U
    rw [card_union_of_disjoint (separate hp le_rfl),star_card,tail_card hp]
    omega
  by_cases height : 2*r ≤ h+2
  · have := card_le_univ U
    omega
  let i := h-r+1
  obtain ⟨y,hy⟩ := hw (p i)
  obtain ⟨q,hq,hend⟩ := geodesic hc z y
  let s := G.dist z y
  have hsh : s ≤ h := hm y (mem_univ _)
  have hip : i ≤ h := by omega
  have hdist : r ≤ G.dist (p i) (q s) := by rw [show q s = y from hend]; exact hy
  have hlen : r ≤ i+s := by
    have hh : G.dist (p i) y ≤ G.dist (p i) z + G.dist z y := hc.dist_triangle
    rw [SimpleGraph.dist_comm (u:=p i) (v:=z),hp.level i hip] at hh
    exact hy.trans hh
  let W := tail q (s-(r-i)+2) s
  have sw : W.card = r-i-1 := by
    unfold W
    rw [tail_card hq]
    omega
  have hsep : Disjoint U W := disjoint_union_left.mpr
    ⟨separate hq (by omega : 2 ≤ s-(r-i)+2),suffix hc hp hq hsh hip (by omega) hdist⟩
  have htot := card_le_univ (U ∪ W)
  rw [card_union_of_disjoint hsep,su,sw] at htot
  omega

theorem order_bound (hc : G.Connected) (hw : Wide G r) (hr : 2 ≤ r) :
    2*r + G.maxDegree ≤ Fintype.card V + 2 := by
  let _ := hc.nonempty
  obtain ⟨z,he⟩ := G.exists_maximal_degree_vertex
  rw [he]
  exact order_at hc hw hr z

#print axioms order_bound
end
end RadiusGap
