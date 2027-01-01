import Shift

/-! A three-color counterexample with a fourth, separate pile. -/
namespace Nested.Side
open Seven.Clock
set_option maxHeartbeats 2000000

structure Trio where
  red : Nat
  green : Nat
  blue : Nat
  deriving DecidableEq, Repr

def total (x : Trio) := x.red+x.green+x.blue

def board (k : Nat) (x : Trio) : Board := [(x.red,1),(x.green,0),(x.blue,k-4)]

/-- At most two red, at most three red and green together, and at most
k in total. At least one token must be taken. -/
abbrev Step (k : Nat) (x y : Trio) :=
  y.red≤x.red ∧ y.green≤x.green ∧ y.blue≤x.blue ∧
  x.red≤y.red+2 ∧ x.red+x.green≤y.red+y.green+3 ∧
  total x≤total y+k ∧ total y<total x

theorem same_rules {k : Nat} (hk : 4≤k) (x y : Trio) :
    Step k x y ↔ go (board k x) (board k y) := by
  simp only [go,Step,total,board,mass]
  constructor
  · intro h
    exact ⟨.cons (by omega) (by omega) (.cons (by omega) (by omega)
      (.cons (by omega) (by omega) (.nil _))),by omega⟩
  · rintro ⟨g,h⟩
    cases g with
    | cons a b g =>
      cases g with
      | cons c d g =>
        cases g with
        | cons e f _ => omega

theorem complete {k : Nat} (hk : 4≤k) (x : Trio) {y : Board}
    (h : go (board k x) y) : ∃ z,board k z=y ∧ Step k x z := by
  have g := h.1
  unfold board at g
  cases g with
  | @cons _ _ _ r _ _ _ _ g =>
    cases g with
    | @cons _ _ _ v _ _ _ _ g =>
      cases g with
      | @cons _ _ _ b _ _ _ _ g =>
        cases g
        exact ⟨⟨r,v,b⟩,rfl,(same_rules hk _ _).mpr h⟩

abbrev State := Trio × Nat
def side (k : Nat) (x y : State) :=
  (Step k x.1 y.1 ∧ x.2=y.2) ∨ (x.1=y.1 ∧ y.2<x.2)

def size (x : State) := total x.1+x.2

theorem smaller (k : Nat) (x y : State) (m : side k x y) : size y<size x := by
  unfold size
  rcases m with ⟨q,r⟩|⟨q,r⟩
  · unfold Step at q;omega
  · rw [q];omega

noncomputable def D (k : Nat) (x : Trio) (s : Nat) :=
  value (side k) size (smaller k) (x,s)

abbrev Box (k : Nat) (x : Trio) := x.red≤4 ∧ x.green≤6 ∧ x.blue<k

theorem closed {k : Nat} {x y : Trio} (h : Box k x) (m : Step k x y) :
    Box k y := by unfold Box Step at *;omega

def stateList (r g b : Nat) : List Trio :=
  (List.range r).flatMap fun i =>
    (List.range g).flatMap fun j =>
      (List.range b).map fun l => ⟨i,j,l⟩

theorem state_iff (r g b : Nat) (y : Trio) :
    y∈stateList r g b ↔ y.red<r ∧ y.green<g ∧ y.blue<b := by
  obtain ⟨i,j,l⟩ := y
  simp [stateList,List.mem_flatMap,List.mem_map]
  constructor
  · rintro ⟨a,h,b,g,c,l,rfl,rfl,rfl⟩;exact ⟨h,g,l⟩
  · rintro ⟨h,p,v⟩;exact ⟨_,h,_,p,_,v,rfl,rfl,rfl⟩

def children (k : Nat) (x : Trio) :=
  (stateList (x.red+1) (x.green+1) (x.blue+1)).filter (fun y => decide (Step k x y))

theorem child_iff (k : Nat) (x y : Trio) : y∈children k x ↔ Step k x y := by
  simp only [children,List.mem_filter,state_iff,decide_eq_true_iff,Step]
  omega

end Nested.Side
