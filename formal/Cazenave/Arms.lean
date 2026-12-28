import Cazenave.Rays

/-! The two shortest paths intersect only at their initial point. If their
first neighbors are adjacent, skip the initial point when joining the paths. -/
namespace RadiusGap
open SimpleGraph Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000
variable {V : Type*}

structure Arms (G : SimpleGraph V) (c : V) (p q : ℕ → V) (r s : ℕ) : Prop where
  conn : G.Connected
  size : 3 ≤ r
  left : Ray G c p r
  right : Ray G c q s
  short : s < r
  far : r ≤ G.dist (p 2) (q s)

variable {G : SimpleGraph V} {c : V} {p q : ℕ → V} {r s i j k l : ℕ}

namespace Arms
variable (h : Arms G c p q r s)
include h

theorem gap (hi : i ≤ r) (hj : j ≤ s) :
    r ≤ (2-i+(i-2)) + G.dist (p i) (q j) + (s-j) := by
  have ht : G.dist (p 2) (q s) ≤ G.dist (p 2) (q j) + G.dist (q j) (q s) :=
    h.conn.dist_triangle
  have hu : G.dist (p 2) (q j) ≤ G.dist (p 2) (p i) + G.dist (p i) (q j) :=
    h.conn.dist_triangle
  have hs := h.size
  have hv := h.left.distance (i:=2) (by omega) hi
  have hw := h.right.along j s hj le_rfl
  have hf := h.far
  omega

theorem length : r ≤ s+2 := by
  have ht := h.gap (Nat.zero_le _) (Nat.zero_le _)
  rw [h.left.start,h.right.start,dist_self] at ht
  omega

theorem both (hi : i ≤ r) (hj : j ≤ s)
    (e : G.dist (p i) (q j) ≤ 1) (hi1 : 1 ≤ i) (hj1 : 1 ≤ j) :
    i = 1 ∧ j = 1 ∧ s+1 = r ∧ G.Adj (p 1) (q 1) := by
  have ha := h.gap hi hj
  have hb := h.short
  have hd : G.dist c (p i) ≤ G.dist c (q j) + G.dist (q j) (p i) := h.conn.dist_triangle
  rw [h.left.level i hi,h.right.level j hj,SimpleGraph.dist_comm (u:=q j)] at hd
  have hi' : i = 1 := by omega
  have hj' : j = 1 := by omega
  refine ⟨hi',hj',by omega,dist_eq_one_iff_adj.mp ?_⟩
  have h1 : G.dist (p i) (q j) = 1 := by omega
  rwa [hi',hj'] at h1

theorem apart (hi : i ≤ r) (hj : j ≤ s) (hj1 : 1 ≤ j) : p i ≠ q j := by
  intro e
  have he : i = j := by rw [← h.left.level i hi,← h.right.level j hj,e]
  have ha := h.gap hi hj
  rw [e,dist_self] at ha
  have hb := h.short
  omega

theorem contacts {v : V} (hi : i ≤ r) (hj : j ≤ s)
    (hx : G.Adj v (p i)) (hy : G.Adj v (q j)) (he : i=j) :
    i = 0 ∨ i = 1 := by
  have ha := h.gap hi hj
  have hb := h.short
  have hh : G.dist (p i) (q j) ≤ G.dist (p i) v + G.dist v (q j) := h.conn.dist_triangle
  rw [dist_eq_one_iff_adj.mpr hx.symm,dist_eq_one_iff_adj.mpr hy] at hh
  omega

theorem join_at (t : ℕ) (ht : (t=0 ∧ ¬G.Adj (p 1) (q 1)) ∨ (t=1 ∧ G.Adj (p 1) (q 1)))
    (hk : k ≤ r-t) (hl : r-t < l) (hb : l ≤ 2*r-2) (hj : l-(r-t) ≤ s) :
    G.Adj (p (r-k)) (q (l-(r-t))) ↔ l=k+1 := by
  have hr := h.size
  by_cases hc : r-k=0
  · have e : t=0 := by omega
    rw [hc,h.left.start,← h.right.start,h.right.links h.conn (Nat.zero_le _) hj]
    omega
  · constructor
    · intro he
      have hh := h.both (Nat.sub_le _ _) hj (dist_eq_one_iff_adj.mpr he).le (by omega) (by omega)
      rcases ht with ⟨_,h0⟩|⟨_,_⟩
      · exact (h0 hh.2.2.2).elim
      · omega
    · intro he
      have e : l-(r-t) = 1 := by omega
      have e' : r-k = 1 := by omega
      rw [e',e]
      exact ht.resolve_left (fun h' ↦ by omega) |>.2

end Arms

structure Chain (G : SimpleGraph V) (n : ℕ) (f : ℕ → V) : Prop where
  inject : ∀ i ≤ n, ∀ j ≤ n, f i = f j → i=j
  links : ∀ i ≤ n, ∀ j ≤ n, G.Adj (f i) (f j) ↔ i=j+1 ∨ j=i+1

theorem Arms.chain (h : Arms G c p q r s) :
    ∃ f : ℕ → V, Chain G (2*r-2) f ∧
      ∀ i ≤ 2*r-2, (∃ j ≤ r, f i = p j) ∨ (∃ j ≤ s, f i = q j) := by
  let t := if G.Adj (p 1) (q 1) then 1 else 0
  have hh := h.size
  have hh' := h.length
  have ht : (t=0 ∧ ¬G.Adj (p 1) (q 1)) ∨ (t=1 ∧ G.Adj (p 1) (q 1)) := by
    dsimp [t]
    split <;> simp_all only [and_true,or_true,not_true_eq_false,and_false,or_false,not_false_eq_true]
  have hs : ∀ l ≤ 2*r-2, l-(r-t) ≤ s := by
    intro l hl
    rcases ht with ⟨h0,_⟩|⟨h1,he⟩
    · omega
    · have := h.both (i:=1) (by omega) (j:=1) (by omega)
        (dist_eq_one_iff_adj.mpr he).le le_rfl le_rfl
      omega
  let f := fun i ↦ if i ≤ r-t then p (r-i) else q (i-(r-t))
  refine ⟨f,⟨?_,?_⟩,?_⟩
  · intro i hi j hj he
    unfold f at he
    split_ifs at he with h1 h2 h3
    · have := h.left.inject (Nat.sub_le _ _) (Nat.sub_le _ _) he
      omega
    · exact (h.apart (Nat.sub_le _ _) (hs j hj) (by omega) he).elim
    · exact (h.apart (Nat.sub_le _ _) (hs i hi) (by omega) he.symm).elim
    · have := h.right.inject (hs i hi) (hs j hj) he
      omega
  · intro i hi j hj
    unfold f
    split_ifs with h1 h2 h3
    · rw [h.left.links h.conn (Nat.sub_le _ _) (Nat.sub_le _ _)]
      omega
    · rw [h.join_at t ht h1 (lt_of_not_ge h2) hj (hs j hj)]
      omega
    · rw [SimpleGraph.adj_comm,h.join_at t ht h3 (lt_of_not_ge h1) hi (hs i hi)]
      omega
    · rw [h.right.links h.conn (hs i hi) (hs j hj)]
      omega
  · intro i hi
    unfold f
    split
    · exact Or.inl ⟨_,Nat.sub_le _ _,rfl⟩
    · exact Or.inr ⟨_,hs i hi,rfl⟩

#print axioms Arms.chain
end
end RadiusGap
