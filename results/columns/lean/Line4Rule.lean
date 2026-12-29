import Period
import Line4

namespace Chain.Line4
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem winner (n : Nat) :
    First graph n ↔ 3 ≤ n := by
  exact classify (a := Line4Scan) certified (c := 5) (p := 5)
    (by decide) (by decide) (fun n => 3 ≤ n)
    (by intro n hn; omega) (by decide) n

theorem starts_map (x r y : Nat) (hr : r < graph.length) :
    Losing graph (single x r y) ↔
      Line4Scan.fin (Line4Scan.read 0 (single (clip 1 5 x) r (clip 1 5 y))) = true :=
  opening_clip (a := Line4Scan) certified (c := 1) (p := 5) (by decide)
    (by decide) (by decide) x r y hr

#print axioms winner
#print axioms starts_map
#print axioms outcome

end Chain.Line4
