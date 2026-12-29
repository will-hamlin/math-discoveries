import Replay

set_option maxHeartbeats 0
set_option maxRecDepth 32768

#verify_scan "../tables/Line3.txt" as Line3Scan

namespace Chain.Line3

def graph : Graph := [2, 5, 2]

theorem graph_checked : Line3Scan.g = graph := rfl

theorem certified : Kernel graph (Line3Scan.yes 0) :=
  recognized Line3Scan Line3Scan.book Line3Scan.verified rfl

theorem outcome {xs : List Nat} (h : Along graph (size graph) xs) :
    Losing graph xs ↔ Line3Scan.fin (Line3Scan.read 0 xs) = true :=
  certified.correct h

end Chain.Line3
