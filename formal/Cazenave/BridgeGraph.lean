import Cazenave.BridgeQuestion

/-! Two copies of a clique with one edge removed. Label a vertex by its
side and its role. The endpoints of the missing edge are none and some none.
Only the two vertices labelled none in their halves are joined across. -/
namespace BridgeRadius
open SimpleGraph Finset
noncomputable section

abbrev Role (n : ℕ) := Option (Option (Fin n))
abbrev Vertex (n : ℕ) := Bool × Role n

def ordinary {n : ℕ} : Role n → Prop
  | some (some _) => True
  | _ => False

def graph (n : ℕ) : SimpleGraph (Vertex n) where
  Adj u v :=
    (u.1 = v.1 ∧ u.2 ≠ v.2 ∧ (ordinary u.2 ∨ ordinary v.2)) ∨
    (u.1 ≠ v.1 ∧ u.2 = none ∧ v.2 = none)
  symm := by
    constructor
    intro u v h
    rcases h with ⟨a,b,c⟩|⟨a,b,c⟩
    · exact .inl ⟨a.symm,b.symm,c.symm⟩
    · exact .inr ⟨a.symm,c,b⟩
  loopless := by
    constructor
    intro v h
    exact h.elim (fun e ↦ e.2.1 rfl) (fun e ↦ e.1 rfl)

variable {n : ℕ}

theorem order (n : ℕ) : Fintype.card (Vertex n) = 2*(n+2) := by
  simp [Vertex,Role,Nat.add_assoc]

def depth : Role n → ℕ
  | none => 0
  | some none => 2
  | some (some _) => 1

def height (v : Vertex n) : ℕ := if v.1 then 3 + depth v.2 else 2 - depth v.2

private theorem step {u v : Vertex n} (h : (graph n).Adj u v) :
    height v ≤ height u + 1 := by
  rcases u with ⟨(_|_),(_|(_|i))⟩ <;> rcases v with ⟨(_|_),(_|(_|j))⟩ <;>
    simp [height,depth,graph,ordinary] at h ⊢

theorem walk_bound {u v : Vertex n} (p : (graph n).Walk u v) :
    height v ≤ height u + p.length := by
  induction p with
  | nil => simp
  | cons h p ih =>
    rw [Walk.length_cons]
    have := step h
    omega

private theorem inside (hn : 0 < n) (b : Bool) (r : Role n) :
    (graph n).edist (b,none) (b,r) ≤ 2 := by
  rcases r with _|(_|i)
  · rw [SimpleGraph.edist_self]
    norm_num
  · let c : Vertex n := (b,some (some ⟨0,hn⟩))
    have h₁ : (graph n).edist (b,none) c = 1 := edist_eq_one_iff_adj.mpr
      (by simp [graph,c,ordinary])
    have h₂ : (graph n).edist c (b,some none) = 1 := edist_eq_one_iff_adj.mpr
      (by simp [graph,c,ordinary])
    exact le_trans (SimpleGraph.edist_triangle (v:=c)) (by rw [h₁,h₂]; norm_num)
  · have h : (graph n).edist (b,none) (b,some (some i)) = 1 :=
      edist_eq_one_iff_adj.mpr (by simp [graph,ordinary])
    rw [h]
    norm_num

private theorem cross (a b : Bool) : (graph n).edist (a,none) (b,none) ≤ 1 := by
  by_cases e : a = b
  · rw [e,SimpleGraph.edist_self]
    norm_num
  · exact (edist_eq_one_iff_adj.mpr (by simp [graph,e])).le

private theorem center_bound (hn : 0 < n) (a : Bool) (v : Vertex n) :
    (graph n).edist (a,none) v ≤ 3 := by
  calc
    _ ≤ (graph n).edist (a,none) (v.1,none) +
        (graph n).edist (v.1,none) v := SimpleGraph.edist_triangle
    _ ≤ 1 + 2 := add_le_add (cross a v.1) (inside hn v.1 v.2)
    _ = 3 := by norm_num

theorem metric (hn : 0 < n) :
    (graph n).Connected ∧ (graph n).radius = 3 ∧ (graph n).diam = 5 := by
  have hr : (graph n).radius ≤ 3 :=
    radius_le_eccent.trans ((eccent_le_iff (false,none) _).mpr (center_bound hn false))
  have hf : (graph n).radius ≠ ⊤ := ne_top_of_le_ne_top (by simp) hr
  have hc : (graph n).Connected := radius_ne_top_iff.mp hf
  have hu : (graph n).ediam ≤ 5 := by
    refine ediam_le_iff.mpr fun u v ↦ ?_
    calc
      _ ≤ (graph n).edist u (u.1,none) + (graph n).edist (u.1,none) v :=
        SimpleGraph.edist_triangle
      _ ≤ 2 + 3 := add_le_add (by rw [SimpleGraph.edist_comm]; exact inside hn u.1 u.2)
          (center_bound hn u.1 v)
      _ = 5 := by norm_num
  have hl : 5 ≤ (graph n).ediam := by
    let u : Vertex n := (false,some none)
    let v : Vertex n := (true,some none)
    obtain ⟨p,hp⟩ := hc.exists_walk_length_eq_dist u v
    have h := walk_bound p
    have h5 : 5 ≤ (graph n).dist u v := by
      simpa [height,u,v,depth,hp] using h
    apply le_trans _ (edist_le_ediam (G:=graph n) (u:=u) (v:=v))
    rw [← (hc u v).coe_dist_eq_edist]
    exact_mod_cast h5
  have hd := le_antisymm hu hl
  have hlr : 3 ≤ (graph n).radius := by
    have h := hl.trans ediam_le_two_mul_radius
    rw [← ENat.natCast_toNat hf] at h ⊢
    norm_cast at h ⊢
    omega
  exact ⟨hc,le_antisymm hr hlr,by rw [SimpleGraph.diam,hd]; simp⟩

#print axioms metric
end
end BridgeRadius
