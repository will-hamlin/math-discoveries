import Period
import Line1

namespace Chain.Line1
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem winner (n : Nat) :
    First graph n ↔ n % 2 = 1 := by
  exact classify (a := Line1Scan) certified (c := 2) (p := 2)
    (by decide) (by decide) (fun n => n % 2 = 1)
    (by intro n hn; omega) (by decide) n

theorem starts_map (x r y : Nat) (hr : r < graph.length) :
    Losing graph (single x r y) ↔
      Line1Scan.fin (Line1Scan.read 0 (single (clip 1 2 x) r (clip 1 2 y))) = true :=
  opening_clip (a := Line1Scan) certified (c := 1) (p := 2) (by decide)
    (by decide) (by decide) x r y hr

#print axioms winner
#print axioms starts_map
#print axioms outcome

end Chain.Line1
