import Blocks

-- The two nontrivial factors through 4 are 2! and 4!.
theorem Auxiliary.control : Auxiliary.count 4 = 48 := by decide

#print axioms Auxiliary.control
#print axioms Auxiliary.criterion
#print axioms Auxiliary.band
#print axioms Auxiliary.cap
#print axioms Auxiliary.full_tail
#print axioms Auxiliary.wins_iff
#print axioms Auxiliary.past_iff
#print axioms Auxiliary.transport
#print axioms Auxiliary.decode
#print axioms Auxiliary.word_count
#print axioms Auxiliary.collide
#print axioms Auxiliary.common
#print axioms Auxiliary.rays
