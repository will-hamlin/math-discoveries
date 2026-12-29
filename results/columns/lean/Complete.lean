import Replay

set_option maxHeartbeats 0
set_option maxRecDepth 32768

#verify_scan "../tables/Complete.txt" as CompleteScan

namespace Chain.Complete

def graph : Graph := [14, 13, 11, 7]

theorem graph_checked : CompleteScan.g = graph := rfl

theorem certified : Kernel graph (CompleteScan.yes 0) :=
  recognized CompleteScan CompleteScan.book CompleteScan.verified rfl

theorem outcome {xs : List Nat} (h : Along graph (size graph) xs) :
    Losing graph xs ↔ CompleteScan.fin (CompleteScan.read 0 xs) = true :=
  certified.correct h

end Chain.Complete
