import Period
import Diamond

namespace Chain.Diamond
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem winner (n : Nat) :
    First graph n ↔ 0 < n ∧ n ≠ 2 ∧ n % 7 ≠ 3 := by
  exact classify (a := DiamondScan) certified (c := 13) (p := 7)
    (by decide) (by decide) (fun n => 0 < n ∧ n ≠ 2 ∧ n % 7 ≠ 3)
    (by intro n hn; omega) (by decide) n

theorem starts_map (x r y : Nat) (hr : r < graph.length) :
    Losing graph (single x r y) ↔
      DiamondScan.fin (DiamondScan.read 0 (single (clip 4 7 x) r (clip 4 7 y))) = true :=
  opening_clip (a := DiamondScan) certified (c := 4) (p := 7) (by decide)
    (by decide) (by decide) x r y hr

#print axioms winner
#print axioms starts_map
#print axioms outcome

end Chain.Diamond
