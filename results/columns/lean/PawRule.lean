import Period
import Paw

namespace Chain.Paw
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem winner (n : Nat) :
    First graph n ↔ 0 < n ∧ n ≠ 2 := by
  exact classify (a := PawScan) certified (c := 11) (p := 7)
    (by decide) (by decide) (fun n => 0 < n ∧ n ≠ 2)
    (by intro n hn; omega) (by decide) n

theorem starts_map (x r y : Nat) (hr : r < graph.length) :
    Losing graph (single x r y) ↔
      PawScan.fin (PawScan.read 0 (single (clip 4 7 x) r (clip 4 7 y))) = true :=
  opening_clip (a := PawScan) certified (c := 4) (p := 7) (by decide)
    (by decide) (by decide) x r y hr

#print axioms winner
#print axioms starts_map
#print axioms outcome

end Chain.Paw
