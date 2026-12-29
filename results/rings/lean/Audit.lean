import Return
import Uniform

/-! Check the statements directly against the rules of play.
No packed computation is needed for the uniform theorems. -/
namespace Rings
open Rooms

variable {n m : Nat}

theorem rules (s t : State n m) :
    Move (ring n) s t ↔ s ≠ t ∧ ∀ v, (∀ i, s v i → t v i) ∧
      ∀ i, t v i → ¬s v i → ∃ w j, s w j ∧
        ((v = w ∧ i ≠ j) ∨ ((v ≠ w ∧ (turn v 1 = w ∨ turn w 1 = v)) ∧ i = j)) := Iff.rfl

theorem last_move_wins (s : State n m) :
    Losing (ring n) s ↔ ∀ t, Move (ring n) s t → ¬Losing (ring n) t := by rw [Losing]

theorem all_positions (hm : 0 < m) {s : State n m} (h : Reached n m s) :
    (Losing (ring n) s ↔ Recognized (ring n) s) ∧
    (¬Losing (ring n) s ↔ ∃ t, Move (ring n) s t ∧ Recognized (ring n) t) ∧
    (∀ t, Move (ring n) s t → (Losing (ring n) t ↔ Recognized (ring n) t)) := by
  obtain ⟨_,_,a,g⟩ := arc_exists h
  refine ⟨recognize hm a g,strategy hm a g,?_⟩
  intro t k
  obtain ⟨_,_,_,ar,ht⟩ := next_gap a g k.2
  exact recognize hm ar ht

theorem cycle_law (hm : 0 < m) : ∃ p, m+2 ≤ p ∧ Period m p ∧
    First (ring (p-2)) m ∧ ¬First (ring (p-1)) m ∧ ¬First (ring p) m := by
  obtain ⟨k,hk,r⟩ := pure_period hm
  have t := suffix hm hk ⟨1,r⟩
  exact ⟨k,t.1,r,t.2⟩

#print axioms rules
#print axioms last_move_wins
#print axioms all_positions
#print axioms solution
#print axioms opening
#print axioms any_start
#print axioms recover
#print axioms pure_period
#print axioms capacity
#print axioms suffix
#print axioms cycle_law

end Rings
