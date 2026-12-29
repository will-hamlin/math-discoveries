import Replay

set_option maxHeartbeats 0
set_option maxRecDepth 32768

#verify_scan "../tables/Line1.txt" as Line1Scan

namespace Chain.Line1

def graph : Graph := [0]

theorem graph_checked : Line1Scan.g = graph := rfl

theorem certified : Kernel graph (Line1Scan.yes 0) :=
  recognized Line1Scan Line1Scan.book Line1Scan.verified rfl

theorem outcome {xs : List Nat} (h : Along graph (size graph) xs) :
    Losing graph xs ↔ Line1Scan.fin (Line1Scan.read 0 xs) = true :=
  certified.correct h

end Chain.Line1
