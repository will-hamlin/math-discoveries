import Strategy

namespace Longest.Rules
open Move

/-- The split at the first full window returns one unit at zero. -/
theorem control : (Rules.mk 3 2 (by decide) (by decide)).give (split 2) 0 = 1 := by decide

end Longest.Rules

#print axioms Longest.Rules.difference
#print axioms Longest.Rules.no_touch
#print axioms Longest.Rules.split_front
#print axioms Longest.Rules.least_front
#print axioms Longest.Rules.finite_budget
#print axioms Longest.Rules.length_bound
#print axioms Longest.Rules.best_exists
#print axioms Longest.Rules.Policy.optimal
#print axioms Longest.Rules.lazy_unique
#print axioms Longest.Rules.all_counts
#print axioms Longest.Rules.uniqueness
#print axioms Longest.Rules.factor
#print axioms Longest.Rules.two_phases
#print axioms Longest.Rules.control
