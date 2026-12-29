import Replay

set_option maxHeartbeats 0
set_option maxRecDepth 32768

#verify_scan "../tables/Line2.txt" as Line2Scan

namespace Chain.Line2

def graph : Graph := [2, 1]

theorem graph_checked : Line2Scan.g = graph := rfl

theorem certified : Kernel graph (Line2Scan.yes 0) :=
  recognized Line2Scan Line2Scan.book Line2Scan.verified rfl

theorem outcome {xs : List Nat} (h : Along graph (size graph) xs) :
    Losing graph xs ↔ Line2Scan.fin (Line2Scan.read 0 xs) = true :=
  certified.correct h

end Chain.Line2
