import Game
import Minimum
import Board
import OpeningCount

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

open Strip Strip.Scan in
theorem checkedEveryPosition {xs : List Nat} (h : Along 16 xs) :
    ¬Wins (vacancies xs.length (pack xs)) ↔ FourScan.fin (FourScan.read 0 xs) = true :=
  every_position h

open Strip Strip.Scan in
theorem checkedAllOpenings :
    ∀ n x r : Nat, x < n → r < 4 →
      (¬Wins (opening n x r) ↔ rule (n%5) ((x+1)%5) r = true) :=
  all_openings

open Strip.Scan in
theorem checkedEightfold (k : Nat) :
    openingCount (5*k+4) = 8 * openingCount (5*k+3) := eightfold k

#print axioms checkedEightfold
#print axioms checkedEveryPosition
#print axioms checkedAllOpenings
#print axioms checkedRules
#print axioms checkedFourRows
#print axioms checkedOpenings
#print axioms checkedMinimum
