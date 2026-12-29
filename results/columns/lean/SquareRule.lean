import Period
import Square

namespace Chain.Square
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem winner (n : Nat) :
    First graph n ↔ 0 < n ∧ n ≠ 2 ∧ n % 5 ≠ 3 := by
  exact classify (a := SquareScan) certified (c := 5) (p := 5)
    (by decide) (by decide) (fun n => 0 < n ∧ n ≠ 2 ∧ n % 5 ≠ 3)
    (by intro n hn; omega) (by decide) n

theorem starts_map (x r y : Nat) (hr : r < graph.length) :
    Losing graph (single x r y) ↔
      SquareScan.fin (SquareScan.read 0 (single (clip 1 5 x) r (clip 1 5 y))) = true :=
  opening_clip (a := SquareScan) certified (c := 1) (p := 5) (by decide)
    (by decide) (by decide) x r y hr

#print axioms winner
#print axioms starts_map
#print axioms outcome

end Chain.Square
