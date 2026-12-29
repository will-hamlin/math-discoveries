import Lines

/-! Verify every post-opening row for each of the ten lines. -/
namespace StoneValues.Linear.Coins
open Graph
noncomputable section

set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option synthInstance.maxSize 4096

def test (e : Added) : Prop :=
  ∀ a : Mask, a≠0 →
    (∀ b : Mask, edgesOK e a b=true → get e b≠get e a) ∧
    (∀ z : Fin 8, z.val<get e a → ∃ b : Mask, edgesOK e a b=true ∧ get e b=z.val)

theorem row0 : test 0 := by unfold test; decide +kernel
theorem row1 : test 1 := by unfold test; decide +kernel
theorem row2 : test 2 := by unfold test; decide +kernel
theorem row3 : test 3 := by unfold test; decide +kernel
theorem row4 : test 4 := by unfold test; decide +kernel
theorem row5 : test 5 := by unfold test; decide +kernel
theorem row6 : test 6 := by unfold test; decide +kernel
theorem row7 : test 7 := by unfold test; decide +kernel
theorem row8 : test 8 := by unfold test; decide +kernel
theorem row9 : test 9 := by unfold test; decide +kernel

theorem checkedRows (e : Added) : test e := by
  have w : e=0 ∨ e=1 ∨ e=2 ∨ e=3 ∨ e=4 ∨ e=5 ∨ e=6 ∨ e=7 ∨ e=8 ∨ e=9 :=
    (by decide : ∀ a : Added, a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 ∨ a=9) e
  rcases w with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9

end
end StoneValues.Linear.Coins
