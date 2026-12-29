import Period
import Line2

namespace Chain.Line2
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem winner (n : Nat) :
    First graph n ↔ 2 ≤ n ∧ n % 3 ≠ 1 := by
  exact classify (a := Line2Scan) certified (c := 3) (p := 3)
    (by decide) (by decide) (fun n => 2 ≤ n ∧ n % 3 ≠ 1)
    (by intro n hn; omega) (by decide) n

theorem starts_map (x r y : Nat) (hr : r < graph.length) :
    Losing graph (single x r y) ↔
      Line2Scan.fin (Line2Scan.read 0 (single (clip 1 3 x) r (clip 1 3 y))) = true :=
  opening_clip (a := Line2Scan) certified (c := 1) (p := 3) (by decide)
    (by decide) (by decide) x r y hr

#print axioms winner
#print axioms starts_map
#print axioms outcome

end Chain.Line2
