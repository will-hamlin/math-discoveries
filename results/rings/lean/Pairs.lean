import Seats

/-!
A room is a clique. A tip records the occupied labels in each of the
two rooms next to a gap. The tips can agree, and they can even refer
to one physical room. The order for filling existing rooms is inclusion
at both ends. Extending the occupied arc at just one end reverses that
coordinate of the order.
-/
namespace Rings
open Rooms
open Classical
noncomputable section

abbrev Labels (m : Nat) := SetOf m
abbrev Tip (m : Nat) := Labels m × Labels m
abbrev Layer (m : Nat) := Tip m → Prop
abbrev Frame (m : Nat) := Layer m × Layer m

variable {m : Nat}

def empty : Labels m := fun _ => False
def allSeats : Labels m := fun _ => True
def filled : Tip m := (allSeats,allSeats)
def Valid (p : Tip m) := p.1 ≠ empty ∧ p.2 ≠ empty
def Covers (p : Tip m) := ∀ i, p.1 i ∨ p.2 i

def Le (p q : Tip m) := Below p.1 q.1 ∧ Below p.2 q.2
def Cross (p q : Tip m) :=
  (Below q.1 p.1 ∧ Below p.2 q.2) ∨ (Below p.1 q.1 ∧ Below q.2 p.2)

def weight (p : Tip m) := number p.1 + number p.2

theorem present {a : Labels m} : a ≠ empty ↔ ∃ i, a i := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    exact h (funext fun i => propext ⟨fun hi => hn ⟨i,hi⟩,False.elim⟩)
  · rintro ⟨i,hi⟩ e
    rw [e] at hi
    exact hi

theorem below_empty {a : Labels m} (h : Below a empty) : a = empty := by
  exact funext fun i => propext ⟨h i,False.elim⟩

theorem empty_below (a : Labels m) : Below empty a := fun _ h => False.elim h
theorem below_all (a : Labels m) : Below a allSeats := fun _ _ => trivial
theorem le_all (p : Tip m) : Le p filled := ⟨below_all _,below_all _⟩
theorem full_valid (h : 0 < m) : Valid (filled : Tip m) :=
  ⟨present.mpr ⟨⟨0,h⟩,trivial⟩,present.mpr ⟨⟨0,h⟩,trivial⟩⟩

theorem under_trans {a b c : Labels m} (h : Below a b) (k : Below b c) :
    Below a c := fun i hi => k i (h i hi)

theorem under_eq {a b : Labels m} (h : Below a b) (k : Below b a) : a = b :=
  funext fun i => propext ⟨h i,k i⟩

theorem Le.refl (p : Tip m) : Le p p := ⟨below_refl _,below_refl _⟩
theorem Le.trans {p q r : Tip m} (a : Le p q) (b : Le q r) : Le p r :=
  ⟨under_trans a.1 b.1,under_trans a.2 b.2⟩
theorem Le.antisymm {p q : Tip m} (a : Le p q) (b : Le q p) : p = q :=
  Prod.ext (under_eq a.1 b.1) (under_eq a.2 b.2)
theorem Cross.symm {p q : Tip m} (h : Cross p q) : Cross q p := Or.symm h

theorem Le.more {p q : Tip m} (h : Le p q) (hn : p ≠ q) : weight p < weight q := by
  by_cases hx : p.1 = q.1
  · have hy : p.2 ≠ q.2 := fun he => hn (Prod.ext hx he)
    exact Nat.add_lt_add_of_le_of_lt (number_mono h.1) (number_strict h.2 hy)
  · exact Nat.add_lt_add_of_lt_of_le (number_strict h.1 hx) (number_mono h.2)

def Maximal (F : Layer m) (p : Tip m) := F p ∧ ∀ q, F q → Le p q → p = q
def Anti (F : Layer m) := ∀ p, F p → Maximal F p

theorem above {F : Layer m} {p : Tip m} (hp : F p) :
    ∃ q, Maximal F q ∧ Le p q := by
  by_cases h : ∀ q, F q → Le p q → p = q
  · exact ⟨p,⟨hp,h⟩,Le.refl p⟩
  have ex : ∃ q, F q ∧ Le p q ∧ p ≠ q := by
    apply Classical.byContradiction
    exact fun he => h fun q hq hl => Classical.byContradiction fun n => he ⟨q,hq,hl,n⟩
  obtain ⟨q,hq,l,n⟩ := ex
  obtain ⟨r,hr,t⟩ := above hq
  exact ⟨r,hr,l.trans t⟩
termination_by 2*m - weight p
decreasing_by
  have := l.more n
  have : weight q ≤ 2*m := by
    unfold weight
    have := number_le q.1
    have := number_le q.2
    omega
  omega

theorem anti_max (F : Layer m) : Anti (Maximal F) :=
  fun _ hp => ⟨hp,fun q hq h => hp.2 q hq.1 h⟩

/-- Surviving all extensions by one room. -/
def Open (B : Layer m) (p : Tip m) :=
  Valid p ∧ ¬∃ q, B q ∧ Cross p q

/-- Also surviving extensions by a room at each end in the same turn. -/
def Free (s : Frame m) (p : Tip m) :=
  Open s.2 p ∧ ¬∃ q, s.1 q ∧ Le q p

def step (s : Frame m) : Frame m := (s.2,Maximal (Free s))

/-- A frame has antichains and excludes moves between its two layers. -/
def Coherent (s : Frame m) :=
  Anti s.1 ∧ Anti s.2 ∧ (∀ p, s.1 p → Open s.2 p) ∧ (∀ p, s.2 p → Valid p)

theorem step_ok {s : Frame m} (h : Coherent s) : Coherent (step s) := by
  refine ⟨h.2.1,anti_max _,?_,fun _ hx => hx.1.1.1⟩
  intro p hp
  refine ⟨h.2.2.2 p hp,?_⟩
  rintro ⟨q,hq,c⟩
  exact hq.1.1.2 ⟨p,hp,c.symm⟩

end
end Rings
