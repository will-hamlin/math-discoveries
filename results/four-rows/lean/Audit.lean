import Game
import Minimum
import Board

theorem checkedFourRows : Strip.Goal := Strip.four_rows

open Strip in
theorem checkedOpenings :
    (∀ n : Nat, 3 ≤ n → (¬Wins (opening n 1 0) ↔ n%5 = 0 ∨ n%5 = 3 ∨ n%5 = 4)) ∧
    (∀ n : Nat, 4 ≤ n → (¬Wins (opening n 3 1) ↔ n%5 = 1 ∨ n%5 = 2 ∨ n%5 = 4)) :=
  ⟨second_top, fourth_inner⟩

open Strip in
theorem checkedMinimum :
    ¬∃ x r : Nat, ∀ n : Nat, 3 ≤ n → x < n ∧ r < 4 ∧ ¬Wins (opening n x r) :=
  no_single_square

open Strip in
theorem checkedRules {n s : Nat} (h : sub s (strip n)) :
    Wins (vacancies n s) ↔ ∃ m, canTake n s m ∧ ¬Wins (vacancies n (s ||| m)) :=
  game_rule h

#print axioms checkedRules
#print axioms checkedFourRows
#print axioms checkedOpenings
#print axioms checkedMinimum
