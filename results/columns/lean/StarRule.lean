import Period
import Star

namespace Chain.Star
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem winner (n : Nat) :
    First graph n ↔ 0 < n := by
  exact classify (a := StarScan) certified (c := 3) (p := 2)
    (by decide) (by decide) (fun n => 0 < n)
    (by intro n hn; omega) (by decide) n

theorem starts_map (x r y : Nat) (hr : r < graph.length) :
    Losing graph (single x r y) ↔
      StarScan.fin (StarScan.read 0 (single (clip 3 2 x) r (clip 3 2 y))) = true :=
  opening_clip (a := StarScan) certified (c := 3) (p := 2) (by decide)
    (by decide) (by decide) x r y hr

#print axioms winner
#print axioms starts_map
#print axioms outcome

end Chain.Star
