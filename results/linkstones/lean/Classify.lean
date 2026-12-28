import OpeningGoal
import Symmetry

namespace LinkStones

set_option maxHeartbeats 2000000

/-- Classify every first move and count the winning squares. The ten
    representatives suffice by the three proved reflection identities. -/
theorem from_representatives
    (hA1 : ¬Wins (single 0))
    (hB1 : Wins (single 1))
    (hC1 : Wins (single 2))
    (hD1 : Wins (single 3))
    (hB2 : ¬Wins (single 9))
    (hC2 : ¬Wins (single 10))
    (hD2 : ¬Wins (single 11))
    (hC3 : ¬Wins (single 18))
    (hD3 : Wins (single 19))
    (hD4 : ¬Wins (single 27)) :
    OpeningGoal := by
  have cases : ∀ i : Square,
      (representative i = 0 ∧ firstWins i = true) ∨
      (representative i = 1 ∧ firstWins i = false) ∨
      (representative i = 2 ∧ firstWins i = false) ∨
      (representative i = 3 ∧ firstWins i = false) ∨
      (representative i = 9 ∧ firstWins i = true) ∨
      (representative i = 10 ∧ firstWins i = true) ∨
      (representative i = 11 ∧ firstWins i = true) ∨
      (representative i = 18 ∧ firstWins i = true) ∨
      (representative i = 19 ∧ firstWins i = false) ∨
      (representative i = 27 ∧ firstWins i = true) := by
    decide +kernel
  refine ⟨?_,by decide +kernel⟩
  intro i
  change ¬ Wins (single i) ↔ firstWins i = true
  rw [← representative_outcome i]
  rcases cases i with
    ⟨e,t⟩ | ⟨e,t⟩ | ⟨e,t⟩ | ⟨e,t⟩ | ⟨e,t⟩ |
    ⟨e,t⟩ | ⟨e,t⟩ | ⟨e,t⟩ | ⟨e,t⟩ | ⟨e,t⟩
  all_goals rw [e,t]
  · exact iff_of_true hA1 rfl
  · exact iff_of_false (fun h => h hB1) (by decide)
  · exact iff_of_false (fun h => h hC1) (by decide)
  · exact iff_of_false (fun h => h hD1) (by decide)
  · exact iff_of_true hB2 rfl
  · exact iff_of_true hC2 rfl
  · exact iff_of_true hD2 rfl
  · exact iff_of_true hC3 rfl
  · exact iff_of_false (fun h => h hD3) (by decide)
  · exact iff_of_true hD4 rfl

end LinkStones
