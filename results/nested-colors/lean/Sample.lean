import Digits
namespace Nested.Side
set_option maxRecDepth 50000
set_option maxHeartbeats 20000000

theorem t4 : test 4=true := by decide +kernel
theorem t5 : test 5=true := by decide +kernel
theorem t6 : test 6=true := by decide +kernel
theorem t7 : test 7=true := by decide +kernel
theorem t8 : test 8=true := by decide +kernel

theorem tested (k : Nat) (l : 4≤k) (u : k≤8) : test k=true := by
  rcases (show k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 by omega) with rfl|rfl|rfl|rfl|rfl
  · exact t4
  · exact t5
  · exact t6
  · exact t7
  · exact t8

end Nested.Side
