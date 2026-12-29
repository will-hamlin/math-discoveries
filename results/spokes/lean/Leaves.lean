import Value

/-! A fixed graph (or incidence structure) with s additional leaf
edges at one root. A core edge is present exactly when its bit is set.
The value theorem applies to any finite starting mask. -/
namespace Spokes
namespace Leaves

abbrev Incidence := Nat → Nat → Prop

def atVertex (I : Incidence) (v i j : Nat) : Prop :=
  ∀ e, i.testBit e=true → j.testBit e=false → I v e

/-- The surviving core edges form a subset and the leaf count never
increases. Some edge must go. If a leaf edge goes, we use the root
as the common vertex. A cut at its outer endpoint is also a root cut. -/
def Cut (I : Incidence) (root i s j t : Nat) : Prop :=
  (j &&& i)=j ∧ t≤s ∧ (i≠j ∨ s≠t) ∧
    ∃ v, atVertex I v i j ∧ (t<s → v=root)

def rules (I : Incidence) (root : Nat) : Rules where
  edge i j := (j &&& i)=j ∧ ∃ v, atVertex I v i j
  joint i j := atVertex I root i j

variable {I : Incidence} {root i s j t : Nat}

theorem smaller (h : Cut I root i s j t) : j+t<i+s := by
  have q : j≤i := Nat.le_trans (Nat.le_of_eq h.1.symm) Nat.and_le_right
  obtain ⟨_,_,_,_⟩ := h
  omega

noncomputable abbrev G (I : Incidence) (root : Nat) := value (rules I root)

theorem moves (I : Incidence) (root i s z : Nat) :
    (∃ j t, Cut I root i s j t ∧ G I root j t=z) ↔
      reach (rules I root) (G I root) i s z := by
  constructor
  · rintro ⟨j,t,⟨sub,l,d,v,a,e⟩,u⟩
    have m : j≤i := Nat.le_trans (Nat.le_of_eq sub.symm) Nat.and_le_right
    by_cases q : j=i
    · subst j
      exact .inl ⟨t,by omega,u⟩
    · refine .inr ⟨j,t,by omega,⟨sub,v,a⟩,?_,u⟩
      by_cases b : t=s
      · exact .inl b
      · have f := e (by omega)
        subst v
        exact .inr ⟨a,by omega⟩
  · rintro (⟨t,l,u⟩|⟨j,t,q,⟨sub,v,a⟩,d,u⟩)
    · refine ⟨i,t,⟨Nat.and_self _,by omega,by omega,root,?_,fun _ => rfl⟩,u⟩
      intro x one off
      simp [one] at off
    · rcases d with rfl|⟨b,l⟩
      · exact ⟨_,_,⟨sub,by omega,by omega,v,a,by intro h; omega⟩,u⟩
      · exact ⟨_,_,⟨sub,by omega,by omega,root,b,fun _ => rfl⟩,u⟩

theorem mex (I : Incidence) (root i s : Nat) :
    StarKayles.Mex (fun z => ∃ j t, Cut I root i s j t ∧ G I root j t=z)
      (G I root i s) := by
  have r := correct (rules I root) i i (by omega) s
  exact ⟨fun e => r.1 ((moves _ _ _ _ _).mp e),
    fun _ h => (moves _ _ _ _ _).mpr (r.2 _ h)⟩

def Loss (I : Incidence) (root i s : Nat) : Prop :=
  ∀ j t, Cut I root i s j t → ¬Loss I root j t
termination_by i+s
decreasing_by exact smaller (by assumption)

theorem loss (I : Incidence) (root i s : Nat) :
    Loss I root i s ↔ G I root i s=0 := by
  induction len : i+s using Nat.strongRecOn generalizing i s with
  | ind n ih =>
    have recstep {j t : Nat} (h : Cut I root i s j t) :
        Loss I root j t ↔ G I root j t=0 := ih _ (len ▸ smaller h) j t rfl
    have r := mex I root i s
    rw [Loss]
    constructor
    · intro h
      apply Classical.byContradiction
      intro d
      obtain ⟨j,t,q,e⟩ := r.2 0 (Nat.pos_of_ne_zero d)
      exact h _ _ q ((recstep q).mpr e)
    · intro e j t c h
      exact r.1 ⟨j,t,c,((recstep c).mp h).trans e.symm⟩

theorem fixed_graph (I : Incidence) (root i : Nat) :
    ∃ a p, 0<p ∧ a+p≤i+2^((i+1)*(2*i)) ∧
      ∀ s, a≤s → G I root i (s+p)=G I root i s+p := by
  obtain ⟨a,p,t,e,h⟩ := every_game (rules I root) i
  exact ⟨a,p,t,e,fun s u => h s u i (by omega)⟩

theorem unique_loss {s t : Nat} (x : Loss I root i s) (y : Loss I root i t) : s=t :=
  distinct (correct (rules I root) i) (i:=i) (by omega)
    (((loss _ _ _ _).mp x).trans ((loss _ _ _ _).mp y).symm)

end Leaves
end Spokes
