import Book
import Classify

namespace LinkStones

/-- Ten symmetry classes cover every possible first stone. A winning
    opening leaves the next player a certified losing pattern. For a
    losing opening we give a legal second move to such a pattern. -/
theorem all_openings : OpeningGoal := by
  apply from_representatives
  · -- A1
    exact OpenRows.r14238.losing _ (by decide +kernel) (by decide +kernel)
  · -- B1
    apply (wins_iff _).mpr
    exact ⟨0x203, by unfold legal; decide +kernel,
      OpenRows.r14230.losing _ (by decide +kernel) (by decide +kernel)⟩
  · -- C1
    apply (wins_iff _).mpr
    exact ⟨0x40e, by unfold legal; decide +kernel,
      OpenRows.r14228.losing _ (by decide +kernel) (by decide +kernel)⟩
  · -- D1
    apply (wins_iff _).mpr
    exact ⟨0x81c, by unfold legal; decide +kernel,
      OpenRows.r14227.losing _ (by decide +kernel) (by decide +kernel)⟩
  · -- B2
    exact OpenRows.r14229.losing _ (by decide +kernel) (by decide +kernel)
  · -- C2
    exact OpenRows.r14236.losing _ (by decide +kernel) (by decide +kernel)
  · -- D2
    exact OpenRows.r14235.losing _ (by decide +kernel) (by decide +kernel)
  · -- C3
    exact OpenRows.r14234.losing _ (by decide +kernel) (by decide +kernel)
  · -- D3
    apply (wins_iff _).mpr
    exact ⟨0x81c0800, by unfold legal; decide +kernel,
      OpenRows.r14170.losing _ (by decide +kernel) (by decide +kernel)⟩
  · -- D4
    exact OpenRows.r14232.losing _ (by decide +kernel) (by decide +kernel)

#print axioms all_openings

end LinkStones
