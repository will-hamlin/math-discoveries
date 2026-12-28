import Replay

set_option maxHeartbeats 0
set_option maxRecDepth 32000

#replay_boards "board.bin" as Rows through 7932

namespace LinkStones

theorem corner : ¬ Wins (1 : Board) :=
  Rows.r7932.losing 1 (by decide +kernel) (by decide +kernel)

/-- Start at A1. If the opponent plays B1, answer B2. -/
theorem afterB1 : Move 1 3 ∧ Move 3 0x203 ∧ ¬ Wins 0x203 := by
  refine ⟨?_, ?_, Rows.r7931.losing _ (by decide +kernel) (by decide +kernel)⟩ <;>
    rw [legal_iff] <;> unfold legal <;> decide +kernel

/-- If the opponent plays A2, answer B2. -/
theorem afterA2 : Move 1 0x101 ∧ Move 0x101 0x301 ∧ ¬ Wins 0x301 := by
  refine ⟨?_, ?_, Rows.r7930.losing _ (by decide +kernel) (by decide +kernel)⟩ <;>
    rw [legal_iff] <;> unfold legal <;> decide +kernel

/-- If the opponent plays B1 and A2, answer C1, B2 and A3. -/
theorem afterBoth : Move 1 0x103 ∧ Move 0x103 0x10307 ∧ ¬ Wins 0x10307 := by
  refine ⟨?_, ?_, Rows.r7929.losing _ (by decide +kernel) (by decide +kernel)⟩ <;>
    rw [legal_iff] <;> unfold legal <;> decide +kernel

#print axioms corner
#print axioms afterB1
#print axioms afterA2
#print axioms afterBoth

end LinkStones
