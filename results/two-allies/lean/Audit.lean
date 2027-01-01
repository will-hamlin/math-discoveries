import Majority

namespace Longest.Rules

theorem control : tailBound 6 = 38 := by decide

end Longest.Rules

#print axioms Longest.Rules.disjoint_plays
#print axioms Longest.Rules.shortcut
#print axioms Longest.Rules.growth
#print axioms Longest.Rules.distinct_mod
#print axioms Longest.Rules.sparse
#print axioms Longest.Rules.cut
#print axioms Longest.Rules.adjacent
#print axioms Longest.Rules.separated_schedule
#print axioms Longest.Rules.consecutive_schedule
#print axioms Longest.Rules.separated_loss
#print axioms Longest.Rules.six_run
#print axioms Longest.Rules.two_fives
#print axioms Longest.Rules.three_fours
#print axioms Longest.Rules.pair_loss
#print axioms Longest.Rules.complement_team
#print axioms Longest.Rules.majority_tail
#print axioms Longest.Rules.control
