import Termination

namespace Longest.Rules
open Move

/-- Normal play, with both existential winning choices and universal
losing nodes. -/
inductive Seat (r : Rules) : Board → Bool → Prop where
  | take {x : Board} (m : Move) (e : r.Enabled x m) (child : Seat r (r.step x m) false) :
      Seat r x true
  | yield {x : Board} (all : ∀ m, r.Enabled x m → Seat r (r.step x m) true) :
      Seat r x false

variable {r : Rules} {x y : Board} {b : Nat} {i j : Bool} {m : Move}

theorem Seat.unique (p : r.Seat x i) (q : r.Seat x j) : i = j := by
  induction p generalizing j with
  | take m e _ ih =>
    cases q with
    | take => rfl
    | yield all => have := ih (all m e); contradiction
  | yield _ ih =>
    cases q with
    | yield => rfl
    | take m e q => have := ih m e q; contradiction

theorem determined (r : Rules) (f : Budget x b) : ∃ d, r.Seat x d := by
  induction b generalizing x with
  | zero => exact ⟨false,.yield (fun _ e => False.elim (Nat.lt_irrefl _ (f.drop e).1))⟩
  | succ b ih =>
    by_cases p : ∃ m, r.Enabled x m ∧ r.Seat (r.step x m) false
    · obtain ⟨m,e,h⟩ := p
      exact ⟨true,.take m e h⟩
    · refine ⟨false,.yield ?_⟩
      intro m e
      obtain ⟨d,h⟩ := ih (f.drop e).2
      cases d with
      | false => exact False.elim (p ⟨m,e,h⟩)
      | true => exact h

def W (r : Rules) (x : Board) := r.Seat x true

theorem reach (e : r.Enabled x m) (eq : r.step x m = y)
    (small : ∃ b, Budget y b) (l : ¬r.W y) : r.W x := by
  obtain ⟨b,f⟩ := small
  obtain ⟨d,h⟩ := determined r f
  cases d with
  | true => exact False.elim (l h)
  | false => exact .take _ e (eq.symm ▸ h)

theorem refute (all : ∀ m, r.Enabled x m → r.W (r.step x m)) : ¬r.W x := by
  intro h
  have := Seat.unique h (.yield all)
  contradiction

def row (x y z t : Int) : Board :=
  fun i => if i = 0 then x else if i = 1 then y else if i = 2 then z else if i = 3 then t else 0

theorem short_support (x y z t : Int) : ∃ b, Budget (row x y z t) b := by
  let a := row x y z t
  let bound := (mass a 1).toNat + (mass a 2).toNat + (mass a 3).toNat + (mass a 4).toNat
  refine ⟨bound,?_⟩
  intro n
  change mass a n ≤ (bound : Int)
  unfold bound
  by_cases lo : n ≤ 4
  · have h : n = 0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 := by omega
    rcases h with rfl|rfl|rfl|rfl|rfl <;> first | omega | rw [mass];omega
  · have d : 4 ≤ n := by omega
    have eq : mass a n = mass a 4 := by
      clear lo
      induction d with
      | refl => rfl
      | @step j h ih =>
        change 4 ≤ j at h
        have z : a j = 0 := by unfold a row; grind
        rw [mass,ih,z,Int.zero_mul,Int.add_zero]
    omega

theorem to_row {p q s t : Int} (e : r.Enabled x m)
    (eq : r.step x m = row p q s t) (l : ¬ r.W (row p q s t)) : r.W x :=
  reach e eq (short_support _ _ _ _) l

end Longest.Rules
