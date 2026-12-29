import Period
import Complete

namespace Chain.Complete
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem winner (n : Nat) :
    First graph n ↔ 4 ≤ n ∧ n % 5 ≠ 3 := by
  exact classify (a := CompleteScan) certified (c := 5) (p := 5)
    (by decide) (by decide) (fun n => 4 ≤ n ∧ n % 5 ≠ 3)
    (by intro n hn; omega) (by decide) n

theorem starts_map (x r y : Nat) (hr : r < graph.length) :
    Losing graph (single x r y) ↔
      CompleteScan.fin (CompleteScan.read 0 (single (clip 1 5 x) r (clip 1 5 y))) = true :=
  opening_clip (a := CompleteScan) certified (c := 1) (p := 5) (by decide)
    (by decide) (by decide) x r y hr

#print axioms winner
#print axioms starts_map
#print axioms outcome

end Chain.Complete
