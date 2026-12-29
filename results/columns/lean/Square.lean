import Replay

set_option maxHeartbeats 0
set_option maxRecDepth 32768

#verify_scan "../tables/Square.txt" as SquareScan

namespace Chain.Square

def graph : Graph := [10, 5, 10, 5]

theorem graph_checked : SquareScan.g = graph := rfl

theorem certified : Kernel graph (SquareScan.yes 0) :=
  recognized SquareScan SquareScan.book SquareScan.verified rfl

theorem outcome {xs : List Nat} (h : Along graph (size graph) xs) :
    Losing graph xs ↔ SquareScan.fin (SquareScan.read 0 xs) = true :=
  certified.correct h

end Chain.Square
