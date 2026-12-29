import Period
import Fan

namespace Chain.Fan
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem winner (n : Nat) :
    First graph n ↔ 3 ≤ n ∧ n % 17 ≠ 4 := by
  exact classify (a := FanScan) certified (c := 25) (p := 17)
    (by decide) (by decide) (fun n => 3 ≤ n ∧ n % 17 ≠ 4)
    (by intro n hn; omega) (by decide) n

theorem starts_map (x r y : Nat) (hr : r < graph.length) :
    Losing graph (single x r y) ↔
      FanScan.fin (FanScan.read 0 (single (clip 5 17 x) r (clip 5 17 y))) = true :=
  opening_clip (a := FanScan) certified (c := 5) (p := 17) (by decide)
    (by decide) (by decide) x r y hr

#print axioms winner
#print axioms starts_map
#print axioms outcome

end Chain.Fan
