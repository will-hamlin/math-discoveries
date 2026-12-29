import Replay

set_option maxHeartbeats 0
set_option maxRecDepth 32768

#verify_scan "../tables/Triangle.txt" as TriangleScan

namespace Chain.Triangle

def graph : Graph := [6, 5, 3]

theorem graph_checked : TriangleScan.g = graph := rfl

theorem certified : Kernel graph (TriangleScan.yes 0) :=
  recognized TriangleScan TriangleScan.book TriangleScan.verified rfl

theorem outcome {xs : List Nat} (h : Along graph (size graph) xs) :
    Losing graph xs ↔ TriangleScan.fin (TriangleScan.read 0 xs) = true :=
  certified.correct h

end Chain.Triangle
