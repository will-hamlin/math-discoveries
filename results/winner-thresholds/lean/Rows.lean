import Seat

namespace Longest.Rules
open Move
variable (r : Rules)

/-- Base B, costs in units at the two higher first-time combines,
and the next two denominations. -/
def base := r.c + 1
def pay := if r.k = 1 then r.c else r.base
def fee2 := if r.k = 1 then (0 : Int) else if r.k = 2 then r.c else r.base
def third := r.c*r.base + r.pay
def fourth := r.c*r.third + r.c*r.base + r.fee2

theorem rates : 1 ≤ r.c ∧ r.base = r.c+1 ∧ r.c ≤ r.pay ∧ r.pay ≤ r.base ∧
    0 ≤ r.fee2 ∧ r.fee2 ≤ r.pay := by
  have := r.hc
  unfold pay fee2 base
  grind

variable {r} {x y z t : Int} {m : Move}

theorem row_good (l : 0 ≤ x) (p : 0 ≤ y) (q : 0 ≤ z) (s : 0 ≤ t) :
    Good (row x y z t) := by
  intro i; unfold row; grind

theorem root (l : r.base ≤ x) (p : 0 ≤ y) (q : 0 ≤ z) (s : 0 ≤ t) :
    r.Enabled (row x y z t) (split 0) :=
  can_split (row_good (by have := r.rates; omega) p q s) l

theorem firstC (l : r.pay ≤ x) (p : r.c ≤ y) (q : 0 ≤ z) :
    r.Enabled (row x y z 0) (combine 1) := by
  refine ⟨by decide, fun u => ?_⟩
  have := r.hk
  have := r.hc
  simp only [need, window, row]
  unfold pay base at l
  grind (splits := 14)

theorem secondC (l : r.fee2 ≤ x) (p : r.c ≤ y) (q : r.c ≤ z) :
    r.Enabled (row x y z 0) (combine 2) := by
  refine ⟨by decide, fun u => ?_⟩
  have := r.hk
  have := r.hc
  simp only [need,window,row]
  unfold fee2 base at l
  grind (splits := 16)

theorem midS (l : 0 ≤ x) (p : r.base ≤ y) (q : 0 ≤ z) :
    r.Enabled (row x y z 0) (split 1) :=
  can_split (row_good l (by have := r.rates;omega) q (by decide)) p

theorem topS (l : 0 ≤ x) (p : 0 ≤ y) (q : r.base ≤ z) :
    r.Enabled (row x y z 0) (split 2) :=
  can_split (row_good l p (by have := r.rates;omega) (by decide)) q

theorem input (e : r.Enabled (row x y z t) m) :
    (m = split 0 ∧ r.base ≤ x) ∨
    (m = combine 1 ∧ r.pay ≤ x ∧ r.c ≤ y) ∨
    (m = split 1 ∧ r.base ≤ y) ∨
    (m = combine 2 ∧ r.fee2 ≤ x ∧ r.c ≤ y ∧ r.c ≤ z) ∨
    (m = split 2 ∧ r.base ≤ z) ∨ (1 ≤ t ∧ (r.c ≤ z ∨ r.base ≤ t)) := by
  have h := r.hk
  have c := r.hc
  cases m with
  | split j =>
    have v := e.high
    unfold row at v
    unfold base
    grind
  | combine i =>
    have lo := e.2 0
    have p := e.2 1
    have q := e.2 2
    have hi := e.2 i
    have pos : i ≠ 0 := fun z => e.1 (by rw [z])
    simp only [need,window,row] at lo p q hi
    unfold pay fee2 base
    by_cases one : i=1
    · subst i; right; left; grind
    by_cases two : i=2
    · subst i; right; right; right; left; grind
    right; right; right; right; right
    grind

end Longest.Rules


namespace Longest.Rules
open Move
variable (r : Rules) (x y z t : Int)

theorem step0 : r.step (row x y z t) (split 0) = row (x-r.base) (y+1) z t := by
  have := r.hk
  funext u
  simp only [step,change,give,need,row,base]
  grind (splits := 16)

theorem step1 : r.step (row x y z 0) (combine 1) = row (x-r.pay) (y-r.c) (z+1) 0 := by
  have := r.hk
  funext u
  simp only [step,change,give,need,window,row,pay,base]
  grind (splits := 16)

theorem step2 : r.step (row x y z 0) (combine 2) =
    row (x-r.fee2) (y-r.c) (z-r.c) 1 := by
  have := r.hk
  funext u
  simp only [step,change,give,need,window,row,fee2,base]
  grind (splits := 16)

theorem mid_step : r.step (row x y z 0) (split 1) =
    row (x+r.base-r.pay) (y-r.base) (z+1) 0 := by
  have := r.hk
  funext u
  simp only [step,change,give,need,row,pay,base]
  grind (splits := 16)

theorem top_step : r.step (row x y z 0) (split 2) =
    row (x+r.pay-r.fee2) y (z-r.base) 1 := by
  have := r.hk
  funext u
  simp only [step,change,give,need,row,pay,fee2,base]
  grind (splits := 16)

variable {r x y z t}

theorem lone (p : r.W (row x 0 0 1)) :
    r.base ≤ x ∧ ¬r.W (row (x-r.base) 1 0 1) := by
  cases p with
  | take m e h =>
    have v := input e
    have := r.rates
    have eq : m = split 0 := by grind
    subst m
    rw [step0] at h
    exact ⟨by grind, fun w => by have := Seat.unique w h; contradiction⟩

theorem only0 (e : r.Enabled (row x y z 0) (split 0))
    (one : ∀ m, r.Enabled (row x y z 0) m → m = split 0) :
    r.W (row x y z 0) ↔ ¬ r.W (row (x-r.base) (y+1) z 0) := by
  refine ⟨?_,to_row e (step0 _ _ _ _ _)⟩
  intro p q
  cases p with
  | take m v h =>
    rw [one m v,step0] at h
    have := Seat.unique q h
    contradiction

end Longest.Rules
