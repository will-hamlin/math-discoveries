import Replay

/-! Kernel-checked simultaneous induction. -/
set_option maxHeartbeats 0
set_option maxRecDepth 32768

#verify_strip "strategy.txt" as Library

theorem catalog_ok (n : Nat) : Library.all n :=
  Strip.complete Library Library.verified n
