import Centers

/-! Empty-board values for the two-center family. -/
namespace StoneValues.Double
open Classical Graph
noncomputable section
variable {V : Type} [Covered V] {E : Graph V} {a b x : V}

def hub (m n : Nat) : Nat := if m<n then m else m+1+n
def leaf (m n : Nat) : Nat := if m=1 ∧ 0<n then 1 else 0

theorem center_value (t : Double E a b) :
    E.score (single a)=hub (size (Leaves E a b)) (size (Leaves E b a)) := by
  have h : rest E a b (single a)=Leaves E a b := by
    funext v; exact propext ⟨And.left,fun u => ⟨u,u.1⟩⟩
  rw [t.formula t.start,h]
  rfl

theorem leaf_value (t : Double E a b) (u : Leaves E a b x) :
    E.score (single x)=leaf (size (Leaves E a b)) (size (Leaves E b a)) := by
  have h : E.Ready (single x) a :=
    ⟨Ne.symm u.1,x,rfl,(t.symm _ _).mp ((u.2.2 _).mpr rfl)⟩
  have unique : ∀ y, E.Ready (single x) y → y=a := by
    rintro y ⟨_,z,(l : z=x),e⟩
    subst z
    exact (u.2.2 _).mp ((t.symm _ _).mp e)
  let q := take (single x) (single a)
  have s : At E a b q := by
    refine ⟨.inr rfl,fun e => e.elim (Ne.symm u.2.1) (Ne.symm t.diff),?_⟩
    rintro v (e|e)
    · exact .inr ((show v=x from e) ▸ u)
    · exact .inl e
  have r : size (Leaves E a b)=size (rest E a b q)+1 := by
    have v : Leaves E a b=fun y => rest E a b q y ∨ y=x := by
      funext y
      apply propext
      constructor
      · intro g
        by_cases e : y=x
        · exact .inr e
        · exact .inl ⟨g,fun z => z.elim e g.1⟩
      · rintro (e|rfl)
        · exact e.1
        · exact u
    exact (congrArg size v).trans (plus _ (fun z => z.2 (.inl rfl)))
  rw [one_choice h unique,t.formula s]
  unfold leaf
  repeat' first | omega | split

def Targets (m n z : Nat) :=
  hub m n=z ∨ hub n m=z ∨ (0<m ∧ leaf m n=z) ∨ (0<n ∧ leaf n m=z)

theorem starts (t : Double E a b) (z : Nat) :
    E.Starts z ↔ Targets (size (Leaves E a b)) (size (Leaves E b a)) z := by
  constructor
  · rintro ⟨x,e⟩
    by_cases i : x=a
    · subst x; exact .inl (t.center_value.symm.trans e)
    by_cases j : x=b
    · subst x; exact .inr (.inl (t.flip.center_value.symm.trans e))
    rcases t.all x i j with d|d
    · exact .inr (.inr (.inl ⟨pos.mpr ⟨_,d⟩,(t.leaf_value d).symm.trans e⟩))
    · exact .inr (.inr (.inr ⟨pos.mpr ⟨_,d⟩,(t.flip.leaf_value d).symm.trans e⟩))
  · rintro (h|h|⟨f,h⟩|⟨f,h⟩)
    · exact ⟨a,t.center_value.trans h⟩
    · exact ⟨b,t.flip.center_value.trans h⟩
    · obtain ⟨v,e⟩ := pos.mp f
      exact ⟨v,(t.leaf_value e).trans h⟩
    · obtain ⟨v,e⟩ := pos.mp f
      exact ⟨v,(t.flip.leaf_value e).trans h⟩

def initial (m n : Nat) :=
  if m=n ∧ m≤1 then 0 else
  if (m=1 ∧ 2≤n) ∨ (n=1 ∧ 2≤m) then 2 else 1

set_option maxHeartbeats 1400000 in
theorem table (m n : Nat) : Mex (Targets m n) (initial m n) := by
  unfold Mex Targets initial leaf hub
  constructor
  · repeat' first | omega | split
  · intro z
    repeat' first | omega | split

theorem outcome (t : Double E a b) :
    E.value=initial (size (Leaves E a b)) (size (Leaves E b a)) := by
  apply (opening E).unique
  rw [show E.Starts=Targets (size (Leaves E a b)) (size (Leaves E b a))
    from funext (fun z => propext (t.starts z))]
  exact table _ _

theorem small (t : Double E a b) : E.value≤2 := by
  rw [t.outcome]
  unfold initial
  repeat' first | omega | split

end
end StoneValues.Double
