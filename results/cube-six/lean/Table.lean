import Replay

/-! The first 14 masks prove the win. Another 16 masks and 5 lists of
replies suffice to prove the full characterization of turn three. -/
set_option maxHeartbeats 0
set_option maxRecDepth 10000

#cube_replay "proof.bin" as Strategy

namespace CubeSix

/-- Occupy zero, all six unit vectors and the pair 000011. -/
theorem after_three : ¬Wins (0x10001011f : Board) :=
  Strategy.r14 _ (by decide +kernel) (by decide +kernel)

/-- Every move other than one of the fifteen singletons either leaves
a spare or admits a winning reply. This extra row is only for the puzzle. -/
theorem other_moves : CubePack.Answers (allowed 6) 0xfffefee8fee8e880 :=
  Strategy.case6

#print axioms after_three
#print axioms other_moves

end CubeSix
