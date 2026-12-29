import Door
import Starts

/-! Restate the results at the level of adjacency, paths and legal moves. -/
open Rooms
variable {n m : Nat} {E : Graph n} {r : Fin n}

theorem checkedMove (s t : State n m) :
    Move E s t ↔ s ≠ t ∧ ∀ v, (∀ i, s v i → t v i) ∧
      ∀ i, t v i → ¬s v i → ∃ w j, s w j ∧ ((v = w ∧ i ≠ j) ∨ (E v w ∧ i = j)) :=
  Iff.rfl

theorem checkedLoss (s : State n m) :
    Losing E s ↔ ∀ t, Move E s t → ¬ Losing E t := by rw [Losing]

theorem checkedTurns (T : Rooting E r) (s : State n m) (h : Reached E r s) :
    (Losing E s ↔ ∀ v, 0 < number (s v) → number (s v) = T.target s v) ∧
    (¬Losing E s → ∃ t, Move E s t ∧ Losing E t) ∧
    (∀ t, Move E s t → (Losing E t ↔ ∀ v, number (t v) = T.plan s v)) :=
  T.all_turns h

theorem checkedOpening (T : Rooting E r) (i : Fin m) :
    Losing E (start r i) ↔ T.score m r = 1 := T.opening i

theorem checkedMatching (T : Rooting E r) (hm : 0 < m) :
    (¬ First E m ↔ ∃ M : Matching E, ∀ v,
      (∃ xs, xs.length = m - 1 ∧ (v::xs).Nodup ∧ M.Follows v xs) ↔ M.mate v ≠ v) ∧
    (∀ M N : Matching E, M.Test m → N.Test m → M.mate = N.mate) :=
  matching_theorem T hm

theorem checkedStarts (v : Fin n) (i : Fin m) :
    Losing (path n) (start v i) ↔ n % (m+1) ≠ m-1 ∧
      ((v.val+1) % (m+1) = m ∨ (n-v.val) % (m+1) = m) := Path.all_starts v i

theorem checkedWinner (hm : 0 < m) :
    First (path n) m ↔ m ≤ n ∧ n % (m+1) ≠ m-1 := Path.winner n m hm

theorem checkedDoor (moved : Bool) (v : Fin 8) (i : Fin 2) :
    Losing (Door.linked moved) (start v i) ↔ moved = true ∧ v = 4 :=
  Door.puzzle moved v i

#print axioms checkedDoor
#print axioms checkedMove
#print axioms checkedLoss
#print axioms checkedTurns
#print axioms checkedOpening
#print axioms checkedMatching
#print axioms checkedStarts
#print axioms checkedWinner
