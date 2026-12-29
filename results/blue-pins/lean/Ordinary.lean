import Pins
import Checks

/-! Check all ordinary row values through 167 and lift by twelve. -/
namespace BluePins
open StarKayles
set_option maxHeartbeats 0
set_option maxRecDepth 32768

#check_row 0 through 167 as path167

theorem path : Correct value 0 := by
  have rep : ∀ r, r≤0 → Repeat value r 71 12 := by
    intro r h
    have : r=0 := by omega
    subst r
    exact path_period
  apply lift (by decide : 0<12) plain rep path_period
  intro s hs n hn bound
  have : s=0 := by omega
  subst s
  exact passed hn (run_ok path167 _ hn bound)

theorem ordinary (n : Nat) : Mex (Cuts All K n) (K n) := ordinary_of path n

end BluePins
