import Period
import Line3

namespace Chain.Line3
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem winner (n : Nat) :
    First graph n ↔ 0 < n := by
  exact classify (a := Line3Scan) certified (c := 5) (p := 2)
    (by decide) (by decide) (fun n => 0 < n)
    (by intro n hn; omega) (by decide) n

theorem starts_map (x r y : Nat) (hr : r < graph.length) :
    Losing graph (single x r y) ↔
      Line3Scan.fin (Line3Scan.read 0 (single (clip 3 2 x) r (clip 3 2 y))) = true :=
  opening_clip (a := Line3Scan) certified (c := 3) (p := 2) (by decide)
    (by decide) (by decide) x r y hr

#print axioms winner
#print axioms starts_map
#print axioms outcome

end Chain.Line3
