import ScanReplay

/-! A certificate for every position on every four-row board in the
interval domain. -/
set_option maxHeartbeats 0
set_option maxRecDepth 32768

#verify_scan "machine.txt" as FourScan

namespace Strip.Scan

theorem table_correct : Kernel (FourScan.yes 0) :=
  recognized FourScan FourScan.book FourScan.verified rfl

theorem every_position {xs : List Nat} (h : Along 16 xs) :
    ¬Wins (position xs) ↔ FourScan.fin (FourScan.read 0 xs) = true :=
  table_correct.correct h

end Strip.Scan
