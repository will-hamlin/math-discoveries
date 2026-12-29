import Period
import Triangle

namespace Chain.Triangle
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem winner (n : Nat) :
    First graph n ↔ 3 ≤ n ∧ n % 4 ≠ 2 := by
  exact classify (a := TriangleScan) certified (c := 4) (p := 4)
    (by decide) (by decide) (fun n => 3 ≤ n ∧ n % 4 ≠ 2)
    (by intro n hn; omega) (by decide) n

theorem starts_map (x r y : Nat) (hr : r < graph.length) :
    Losing graph (single x r y) ↔
      TriangleScan.fin (TriangleScan.read 0 (single (clip 1 4 x) r (clip 1 4 y))) = true :=
  opening_clip (a := TriangleScan) certified (c := 1) (p := 4) (by decide)
    (by decide) (by decide) x r y hr

#print axioms winner
#print axioms starts_map
#print axioms outcome

end Chain.Triangle
