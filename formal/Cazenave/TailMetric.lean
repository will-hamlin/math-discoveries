import Cazenave.TailWeights

/-! A height function certifies the lower bound on the distance
between the two tips. Every vertex has a short route into the clique. -/
namespace CliqueTails
open SimpleGraph Finset
open scoped Classical
noncomputable section

variable {q m : ℕ} {x y : Point q m}

def altitude : Cell m → ℕ
  | none => m+1
  | some (false,i) => i.val
  | some (true,i) => 2*m+3-i.val

private theorem core_range (hx : x ∈ center q m) :
    m+1 ≤ altitude x.1 ∧ altitude x.1 ≤ m+2 := by
  simp only [center,mem_union,in_zone] at hx
  rcases hx with h|h|h <;> rw [h] <;> simp [altitude,anchor]
  omega

private theorem on_cut {i : Cut m} (hx : x ∈ lower q i) (hy : y ∈ upper q i) :
    altitude x.1 ≤ altitude y.1 + 1 ∧ altitude y.1 ≤ altitude x.1 + 1 := by
  rw [in_zone.mp hx,in_zone.mp hy]
  rcases i with ⟨(_|_),j⟩ <;> simp [altitude] <;> omega

private theorem slope (h : (tails q m).Adj x y) :
    altitude y.1 ≤ altitude x.1 + 1 := by
  rcases h with ⟨_,hx,hy⟩ | ⟨i,⟨hx,hy⟩|⟨hy,hx⟩⟩
  · have h1 := core_range hx
    have h2 := core_range hy
    omega
  · exact (on_cut hx hy).2
  · exact (on_cut hy hx).1

theorem height_bound (p : (tails q m).Walk x y) :
    altitude y.1 ≤ altitude x.1 + p.length := by
  induction p with
  | nil => simp
  | cons h p ih =>
    rw [Walk.length_cons]
    have := slope h
    omega

private theorem ascent (hq : 2 ≤ q) (b : Bool) (n : ℕ) (i : Fin (m+2))
    (hi : i.val+n = m+1) (hx : x.1 = some (b,i)) :
    ∃ z ∈ center q m, (tails q m).edist x z ≤ n := by
  induction n generalizing x i with
  | zero =>
    have e : i = Fin.last (m+1) := Fin.ext (by simp; omega)
    exact ⟨x,at_anchor (b:=b) (by rw [hx,e]; rfl),by simp⟩
  | succ n ih =>
    let j : Fin (m+1) := ⟨i.val,by omega⟩
    let y : Point q m := point hq b j.succ
    have ha : (tails q m).Adj x y := by
      apply toward_edge (i:=(b,j))
      · exact in_zone.mpr hx
      · exact in_zone.mpr rfl
    obtain ⟨z,hz,hd⟩ := ih (x:=y) j.succ (by simp [j]; omega) rfl
    refine ⟨z,hz,?_⟩
    apply le_trans (SimpleGraph.edist_triangle (v:=y))
    rw [edist_eq_one_iff_adj.mpr ha,Nat.cast_succ,add_comm (1:ℕ∞)]
    exact add_le_add_left hd _

private theorem to_center (hq : 2 ≤ q) (x : Point q m) :
    ∃ z ∈ center q m, (tails q m).edist x z ≤ ↑(m+1 : ℕ) := by
  match h : x.1 with
  | none =>
    exact ⟨x,mem_union.mpr (Or.inl (in_zone.mpr h)),by simp⟩
  | some (b,i) =>
    obtain ⟨z,hz,hd⟩ := ascent hq b (m+1-i.val) i (by omega) h
    exact ⟨z,hz,hd.trans (by exact_mod_cast Nat.sub_le _ _)⟩

private theorem center_route (hq : 2 ≤ q) (hx : x ∈ center q m) (y : Point q m) :
    (tails q m).edist x y ≤ ↑(m+2 : ℕ) := by
  obtain ⟨z,hz,hd⟩ := to_center hq y
  have h : (tails q m).edist x z ≤ 1 :=
    edist_le_one_iff_adj_or_eq.mpr (or_iff_not_imp_right.mpr (dense q m x hx z hz))
  apply le_trans (SimpleGraph.edist_triangle (v:=z))
  rw [SimpleGraph.edist_comm (u:=z) (v:=y),show m+2 = 1+(m+1) by omega,Nat.cast_add,Nat.cast_one]
  exact add_le_add h hd

theorem distances (hq : 2 ≤ q) (m : ℕ) :
    (tails q m).Connected ∧ (tails q m).radius = ↑(m+2 : ℕ) ∧ (tails q m).diam = 2*m+3 := by
  let _ := nontrivial hq m
  obtain ⟨z,hz⟩ := has_center hq m
  have hr : (tails q m).radius ≤ ↑(m+2:ℕ) :=
    radius_le_eccent.trans ((eccent_le_iff z _).mpr (center_route hq hz))
  have hf : (tails q m).radius ≠ ⊤ := ne_top_of_le_ne_top (by simp) hr
  have hc := radius_ne_top_iff.mp hf
  have hu : (tails q m).ediam ≤ ↑(2*m+3 : ℕ) := by
    refine ediam_le_iff.mpr fun x y ↦ ?_
    obtain ⟨c,hc,hd⟩ := to_center hq x
    refine le_trans (SimpleGraph.edist_triangle (v:=c)) ?_
    rw [show 2*m+3 = m+1+(m+2) by omega,Nat.cast_add]
    exact add_le_add hd (center_route hq hc y)
  have hl : ↑(2*m+3 : ℕ) ≤ (tails q m).ediam := by
    let u : Point q m := point hq false 0
    let v : Point q m := point hq true 0
    obtain ⟨p,hp⟩ := hc.exists_walk_length_eq_dist u v
    have h : 2*m+3 ≤ (tails q m).dist u v := by
      rw [← hp]
      simpa [altitude,u,v,point] using height_bound p
    apply le_trans _ (edist_le_ediam (G:=tails q m) (u:=u) (v:=v))
    rw [← (hc u v).coe_dist_eq_edist]
    exact_mod_cast h
  have hd := le_antisymm hu hl
  have hlr : ↑(m+2 : ℕ) ≤ (tails q m).radius := by
    have h := hl.trans ediam_le_two_mul_radius
    rw [← ENat.natCast_toNat hf] at h ⊢
    norm_cast at h ⊢
    omega
  exact ⟨hc,le_antisymm hr hlr,by rw [SimpleGraph.diam,hd]; simp⟩

#print axioms distances
end
end CliqueTails
