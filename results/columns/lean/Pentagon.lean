import Replay

set_option maxHeartbeats 0
set_option maxRecDepth 32768

#verify_scan "../tables/Pentagon.txt" as PentagonScan

namespace Chain.Pentagon

def graph : Graph := [24, 20, 10, 5, 3]

theorem graph_checked : PentagonScan.g = graph := rfl

theorem certified : Kernel graph (PentagonScan.yes 0) :=
  recognized PentagonScan PentagonScan.book PentagonScan.verified rfl

theorem outcome {xs : List Nat} (h : Along graph (size graph) xs) :
    Losing graph xs ↔ PentagonScan.fin (PentagonScan.read 0 xs) = true :=
  certified.correct h

end Chain.Pentagon
