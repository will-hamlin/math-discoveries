import Budget
import Cone

/-! Every requested positive score is attained at linear cost, with one universal vertex. -/
namespace StoneValues.Linear
open Classical Graph
noncomputable section

variable {V : Type} [Covered V]

theorem linear (k : Nat) (h : 1≤k) : Realizes k := by
  obtain ⟨_,a,b⟩ := price k h
  exact connect h a b

theorem lower (G : Graph V) : G.value≤order V := by
  apply Nat.le_of_not_gt
  intro u
  obtain ⟨x,v⟩ := (opening G).2 (order V) u
  have := bound G (single x)
  have := left_one x
  omega

def WithinTwo (G : Graph V) := ∀ x y, x=y ∨ G x y ∨ ∃ z, G x z ∧ G z y

omit [Covered V] in
theorem close_by {G : Graph V} {u : V} (s : Simple G) (a : Universal G u) :
    WithinTwo G := by
  intro x y
  by_cases e : x=y
  · exact .inl e
  by_cases l : x=u
  · subst x; exact .inr (.inl ((s.2 _ _).mpr (a y (Ne.symm e))))
  by_cases b : y=u
  · subst y; exact .inr (.inl (a _ l))
  exact .inr (.inr ⟨u,a x l,(s.2 _ _).mpr (a y b)⟩)

theorem band (k : Nat) (h : 0<k) :
    ∃ (V : Type) (_ : Covered V) (G : Graph V) (u : V),
      Simple G ∧ Universal G u ∧ WithinTwo G ∧ G.value=k ∧
      k≤order V ∧ order V≤310*k := by
  obtain ⟨W,c,G,u,s,w,v,o⟩ := linear k h
  exact ⟨W,c,G,u,s,w,close_by s w,v,v ▸ lower G,o⟩

end
end StoneValues.Linear
