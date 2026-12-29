import Checks

namespace StarKayles
set_option maxHeartbeats 0
set_option maxRecDepth 32768

#check_row 0 through 382 as spokes0
#check_row 1 through 382 as spokes1
#check_row 2 through 382 as spokes2
#check_row 3 through 382 as spokes3
#check_row 4 through 382 as spokes4
#check_row 5 through 382 as spokes5
#check_row 6 through 382 as spokes6
#check_row 7 through 382 as spokes7

theorem complete : Correct value 7 := by
  apply lift (by decide : 0<12) plain (fun s _ => after s) path_period
  intro s hs n hn bound
  apply passed hn
  have cert : run value s 1 382 = true := by
    have cases : s=0 ∨ s=1 ∨ s=2 ∨ s=3 ∨ s=4 ∨ s=5 ∨ s=6 ∨ s=7 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact spokes0
    · exact spokes1
    · exact spokes2
    · exact spokes3
    · exact spokes4
    · exact spokes5
    · exact spokes6
    · exact spokes7
  exact run_ok cert _ hn bound

end StarKayles
