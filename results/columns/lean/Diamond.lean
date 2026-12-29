import Replay

set_option maxHeartbeats 0
set_option maxRecDepth 32768

#verify_scan "../tables/Diamond.txt" as DiamondScan

namespace Chain.Diamond

def graph : Graph := [14, 5, 11, 5]

theorem graph_checked : DiamondScan.g = graph := rfl

theorem certified : Kernel graph (DiamondScan.yes 0) :=
  recognized DiamondScan DiamondScan.book DiamondScan.verified rfl

theorem outcome {xs : List Nat} (h : Along graph (size graph) xs) :
    Losing graph xs ↔ DiamondScan.fin (DiamondScan.read 0 xs) = true :=
  certified.correct h

end Chain.Diamond
