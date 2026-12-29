import Period
import Pentagon

namespace Chain.Pentagon
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem winner (n : Nat) :
    First graph n ↔ 2 ≤ n ∧ n % 3 ≠ 1 := by
  exact classify (a := PentagonScan) certified (c := 3) (p := 6)
    (by decide) (by decide) (fun n => 2 ≤ n ∧ n % 3 ≠ 1)
    (by intro n hn; omega) (by decide) n

theorem starts_map (x r y : Nat) (hr : r < graph.length) :
    Losing graph (single x r y) ↔
      PentagonScan.fin (PentagonScan.read 0 (single (clip 1 6 x) r (clip 1 6 y))) = true :=
  opening_clip (a := PentagonScan) certified (c := 1) (p := 6) (by decide)
    (by decide) (by decide) x r y hr

#print axioms winner
#print axioms starts_map
#print axioms outcome

end Chain.Pentagon
