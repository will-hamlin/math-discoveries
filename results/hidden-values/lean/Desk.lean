import Strategy

/-! One plain card, one numbered card per hidden bonus, and a spare coin. -/
namespace StoneValues.HiddenGame.Desk
open Classical Graph
noncomputable section

inductive Dot (m : Nat)
  | start
  | plain
  | card (i : Fin m)
  | bonus (j : Fin m)
  deriving DecidableEq
open Dot

variable {m : Nat}

instance coveredDots (m : Nat) : Covered (Dot m) where
  nodes := [.start,.plain] ++ (List.finRange m).map Dot.card ++ (List.finRange m).map Dot.bonus
  all x := by cases x <;> simp

/-- Card i names itself, its immediate predecessor and, if i=t, an extra letter j.
Use t=m to turn off the extra letter. -/
def names (t j : Nat) (i x : Fin m) : Prop :=
  x=i ∨ x.val+1=i.val ∨ (i.val=t ∧ x.val=j)

def deck (m t j : Nat) : Graph (Dot m)
  | .start,.card _ | .card _,.start | .plain,.start | .start,.plain => True
  | .card i,.bonus x | .bonus x,.card i => names t j i x
  | _,_ => False

def initial (m : Nat) := single (Dot.start (m:=m))

variable {t j : Nat}

theorem simple (m t j : Nat) :
    (∀ x, ¬deck m t j x x) ∧ (∀ x y, deck m t j x y ↔ deck m t j y x) := by
  constructor
  · rintro (_|_|_|_) <;> exact fun h => h
  · rintro (_|_|_|_) (_|_|_|_) <;> rfl

theorem ready (m t j : Nat) (u : Dot m) :
    (deck m t j).Ready (initial m) u ↔ u=.plain ∨ ∃ i, u=.card i := by
  cases u <;> simp [Ready,Touch,initial,single,deck]

theorem hidden (m t j : Nat) (u : Dot m) :
    (deck m t j).Hidden (initial m) u ↔ ∃ i, u=.bonus i := by
  cases u <;> simp [Hidden,Touch,initial,single,deck]

theorem separate (m t j : Nat) : Independent (deck m t j) (initial m) := by
  intro x b y a
  obtain ⟨i,rfl⟩ := (hidden _ _ _ _).mp b
  obtain ⟨z,rfl⟩ := (hidden _ _ _ _).mp a
  exact fun h => h

theorem exposed (i x : Fin m) :
    opens (deck m t j) (initial m) (.card i) (.bonus x) ↔ names t j i x :=
  ⟨And.right,fun h => ⟨(hidden _ _ _ _).mpr ⟨_,rfl⟩,h⟩⟩

theorem plain_free (m t j : Nat) :
    (deck m t j).Free (initial m) .plain := by
  refine ⟨(ready _ _ _ _).mpr (.inl rfl),?_⟩
  intro y b h
  obtain ⟨i,rfl⟩ := (hidden _ _ _ _).mp h
  exact b

theorem free (m t j : Nat) : size ((deck m t j).Free (initial m))=1 := by
  have e : (deck m t j).Free (initial m)=single .plain := by
    funext x; apply propext
    constructor
    · intro u
      rcases (ready _ _ _ _).mp u.1 with rfl|⟨i,rfl⟩
      · rfl
      · exact (u.2 (.bonus i) (Or.inl rfl) ((hidden _ _ _ _).mpr ⟨_,rfl⟩)).elim
    · rintro (rfl : x=.plain); exact plain_free _ _ _
  rw [e]; exact unit _

theorem visible (m t j : Nat) :
    size ((deck m t j).Ready (initial m))=m+1 := by
  have a : size (fun z => ∃ i : Fin m, Dot.card i=z)=m :=
    named Dot.card (fun _ _ b => Dot.card.inj b) (fun _ => Iff.rfl)
  have b : (deck m t j).Ready (initial m)=
      fun z => (∃ i : Fin m, Dot.card i=z) ∨ z=.plain := by
    funext z; apply propext; rw [ready]; simp only [eq_comm (a:=z),or_comm]
  rw [b,plus _ (by simp),a]

end
end StoneValues.HiddenGame.Desk
