import Replay

set_option maxHeartbeats 0
set_option maxRecDepth 32768

#circular_table "../table.txt" as Cylinder

theorem reject_one : Cylinder.fin 1 = false := rfl

theorem sink_one : ∀ x, x < 8 → Cylinder.go 1 x = 1 := by
  intro x h
  have e : x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ x=6 ∨ x=7 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
