import Std

/-! One token from each pile in an arbitrary nonempty selection. Positions
are lists in label order. The newest pile is at the head. The elementary
mex definitions are from the tree-values development. -/
namespace PileCodes
open Classical
noncomputable section

variable {x y z : List Nat} {a b h k m n v : Nat}

inductive Step : List Nat → List Nat → Prop
  | head {x : List Nat} {n : Nat} : Step ((n+1)::x) (n::x)
  | tail {x y : List Nat} {n : Nat} : Step x y → Step (n::x) (n::y)
  | both {x y : List Nat} {n : Nat} : Step x y → Step ((n+1)::x) (n::y)

def Pick (x y : List Nat) := x=y ∨ Step x y

theorem down (p : Step x y) : y.sum < x.sum := by
  induction p <;> simp only [List.sum_cons] <;> omega

theorem within (p : Pick x y) : y.sum ≤ x.sum := by
  rcases p with rfl|p
  · omega
  · exact Nat.le_of_lt (down p)

theorem pick_cons : Pick (n::x) (m::y) ↔ Pick x y ∧ (n=m ∨ n=m+1) := by
  constructor
  · rintro (e|s)
    · cases e; exact ⟨.inl rfl,.inl rfl⟩
    · cases s with
      | head => exact ⟨.inl rfl,.inr rfl⟩
      | tail t => exact ⟨.inr t,.inl rfl⟩
      | both t => exact ⟨.inr t,.inr rfl⟩
  · rintro ⟨(rfl|t),(rfl|rfl)⟩
    · exact .inl rfl
    · exact .inr .head
    · exact .inr (.tail t)
    · exact .inr (.both t)

theorem pick_cases (s : Pick (n::x) z) :
    ∃ m y, z=m::y ∧ Pick x y ∧ (n=m ∨ n=m+1) := by
  cases z with
  | nil => rcases s with p|p <;> cases p
  | cons m y => exact ⟨_,_,rfl,pick_cons.mp s⟩

def Mex (P : Nat → Prop) (x : Nat) :=
  ¬P x ∧ ∀ y, y<x → P y

theorem Mex.unique {P : Nat → Prop} {x y : Nat} (a : Mex P x) (b : Mex P y) : x=y := by
  have l : ¬x<y := fun h => a.1 (b.2 x h)
  have r : ¬y<x := fun h => b.1 (a.2 y h)
  omega

theorem exists_mex {P : Nat → Prop} {n : Nat} (h : ¬P n) : ∃ x, Mex P x := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases u : ∀ m, m<n → P m
    · exact ⟨_,h,u⟩
    · apply byContradiction
      intro no
      exact u (fun m l => byContradiction (fun t => no (ih m l t)))

def mex (P : Nat → Prop) : Nat :=
  if h : ∃ x, Mex P x then choose h else 0

theorem spec {P : Nat → Prop} {n : Nat} (h : ¬P n) : Mex P (mex P) := by
  rw [mex,dif_pos (exists_mex h)]
  exact choose_spec _

def g (x : List Nat) : Nat :=
  mex (fun v => ∃ y, ∃ _p : Step x y, g y=v)
termination_by x.sum
decreasing_by exact down (by assumption)

def offers (x : List Nat) (v : Nat) := ∃ y, Step x y ∧ g y=v

theorem rule (x : List Nat) : Mex (offers x) (g x) ∧ g x≤x.sum := by
  induction e : x.sum using Nat.strongRecOn generalizing x with
  | ind h ih =>
    have no : ¬offers x h := by
      rintro ⟨y,t,u⟩
      have d := down t
      have l := (ih y.sum (by omega) y rfl).2
      omega
    have v : g x=mex (offers x) := by rw [g]; unfold offers; simp
    rw [v]
    have w := spec no
    exact ⟨w,Nat.le_of_not_gt (fun a => no (w.2 _ a))⟩

theorem empty : g []=0 := Nat.eq_zero_of_le_zero (rule []).2

theorem opt (e : n<g x) : ∃ y, Step x y ∧ g y=n := (rule x).1.2 n e

theorem diff (p : Step x y) : g y≠g x := fun e => (rule x).1.1 ⟨y,p,e⟩

theorem upper (p : ∀ y, Step x y → g y≠n) : g x≤n := by
  apply Nat.le_of_not_gt
  intro u
  obtain ⟨y,m,e⟩ := opt u
  exact p y m e

theorem straight (x : List Nat) (n : Nat) : g (n::x)≠g ((n+1)::x) :=
  diff .head

end
end PileCodes
