import Replay

set_option maxHeartbeats 0
set_option maxRecDepth 32768

#verify_scan "../tables/Fan.txt" as FanScan

namespace Chain.Fan

def graph : Graph := [30, 21, 11, 5, 3]

theorem graph_checked : FanScan.g = graph := rfl

theorem certified : Kernel graph (FanScan.yes 0) :=
  recognized FanScan FanScan.book FanScan.verified rfl

theorem outcome {xs : List Nat} (h : Along graph (size graph) xs) :
    Losing graph xs ↔ FanScan.fin (FanScan.read 0 xs) = true :=
  certified.correct h

end Chain.Fan
