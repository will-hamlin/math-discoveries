import Replay

set_option maxHeartbeats 0
set_option maxRecDepth 32768

#verify_scan "../tables/Line4.txt" as Line4Scan

namespace Chain.Line4

def graph : Graph := [2, 5, 10, 4]

theorem graph_checked : Line4Scan.g = graph := rfl

theorem certified : Kernel graph (Line4Scan.yes 0) :=
  recognized Line4Scan Line4Scan.book Line4Scan.verified rfl

theorem outcome {xs : List Nat} (h : Along graph (size graph) xs) :
    Losing graph xs ↔ Line4Scan.fin (Line4Scan.read 0 xs) = true :=
  certified.correct h

end Chain.Line4
