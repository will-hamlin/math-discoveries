import Choices
import Symmetry

/-! Cube relabelings preserve the geometric description of the winning
positions. This lets the finite checks use just one board per reply size. -/
namespace CubeSix

theorem atom_change (g : Fin 11) (i : Square) :
    change g (single i) = single (atIndex g i) := by
  have bit (c j : Square) : has (single c) j ↔ j = c := by
    simp [has,single,j.isLt,Fin.ext_iff]
    omega
  apply extBoard
  intro j
  rw [has_change,bit,bit]
  constructor
  · intro e
    simpa [twice] using congrArg (atIndex g) e
  · rintro rfl
    exact twice g _

theorem or_change (g : Fin 11) (s t : Board) :
    change g (s ||| t) = change g s ||| change g t := by
  apply extBoard
  intro i
  simp only [has_or,has_change]

theorem closed_change (g : Fin 11) (s : Board) :
    closed (change g s) = change g (closed s) := by
  rw [closed,closed,or_change,change_near]

theorem boundary_change (g : Fin 11) (s : Board) :
    boundary (change g s) = change g (boundary s) := by
  apply extBoard
  intro i
  simp only [boundary,change_near,has_change,has_and,has_not]

theorem shape_change (g : Fin 11) {s : Board} (h : Shape s) : Shape (change g s) := by
  obtain ⟨c,d,hd,rfl⟩ := h
  refine ⟨atIndex g c,atIndex g d,?_,?_⟩
  · rw [← atom_change,closed_change,boundary_change,has_change,twice]
    exact hd
  · rw [picture,picture,or_change,← atom_change g c,closed_change,atom_change g d]

def Works (s : Board) : Prop :=
  ∀ d, has (boundary (closed s)) d → ¬Wins (closed s ||| single d)

theorem works_change (g : Fin 11) {s : Board} (h : Works s) : Works (change g s) := by
  intro d hd
  rw [closed_change,boundary_change,has_change] at hd
  have e := (not_congr (same_outcome g (closed s ||| single (atIndex g d)))).mpr (h _ hd)
  rw [or_change,atom_change,twice,← closed_change] at e
  exact e

theorem works_transport (xs : List Nat) {s : Board} (h : Works s) : Works (transport xs s) := by
  induction xs generalizing s with
  | nil => exact h
  | cons _ _ ih => exact ih (works_change _ h)

def Necessary (s : Board) : Prop := ∀ t, legal s t → ¬Wins t → Shape t
def FromFirst (a : Board) : Prop := ∀ s, legal a s → Necessary s

theorem necessary_back (g : Fin 11) {s : Board} (h : Necessary (change g s)) : Necessary s := by
  intro t ht hl
  have e := shape_change g (h _ (change_legal g ht) ((not_congr (same_outcome g _)).mpr hl))
  rwa [change_twice] at e

theorem necessary_transport (xs : List Nat) {s : Board}
    (h : Necessary (transport xs s)) : Necessary s := by
  induction xs generalizing s with
  | nil => exact h
  | cons _ _ ih => exact necessary_back _ (ih h)

theorem fromFirst_transport (xs : List Nat) {a : Board} (h : FromFirst a) :
    FromFirst (transport xs a) := by
  induction xs generalizing a with
  | nil => exact h
  | cons g _ ih =>
    rw [transport]
    apply ih
    intro s hs
    apply necessary_back ⟨g % 11,Nat.mod_lt _ (by decide)⟩
    apply h
    have e := change_legal (⟨g % 11,Nat.mod_lt _ (by decide)⟩) hs
    rwa [change_twice] at e

end CubeSix
