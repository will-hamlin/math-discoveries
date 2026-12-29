import Replay

set_option maxHeartbeats 0
set_option maxRecDepth 32768

#verify_scan "../tables/Star.txt" as StarScan

namespace Chain.Star

def graph : Graph := [14, 1, 1, 1]

theorem graph_checked : StarScan.g = graph := rfl

theorem certified : Kernel graph (StarScan.yes 0) :=
  recognized StarScan StarScan.book StarScan.verified rfl

theorem outcome {xs : List Nat} (h : Along graph (size graph) xs) :
    Losing graph xs ↔ StarScan.fin (StarScan.read 0 xs) = true :=
  certified.correct h

end Chain.Star
