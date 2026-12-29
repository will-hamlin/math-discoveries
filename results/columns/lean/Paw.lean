import Replay

set_option maxHeartbeats 0
set_option maxRecDepth 32768

#verify_scan "../tables/Paw.txt" as PawScan

namespace Chain.Paw

def graph : Graph := [6, 5, 11, 4]

theorem graph_checked : PawScan.g = graph := rfl

theorem certified : Kernel graph (PawScan.yes 0) :=
  recognized PawScan PawScan.book PawScan.verified rfl

theorem outcome {xs : List Nat} (h : Along graph (size graph) xs) :
    Losing graph xs ↔ PawScan.fin (PawScan.read 0 xs) = true :=
  certified.correct h

end Chain.Paw
