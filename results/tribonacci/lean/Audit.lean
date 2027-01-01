import Interval

namespace Longest.Rules

theorem tribonacci_value : tribonacci.prices 0 2 = 4 := by
  have a : tribonacci.prices 0 0 = 1 := by rw [prices]; decide
  simp only [prices_succ, val, a]
  decide

end Longest.Rules

#print axioms Longest.Rules.terminal_unique
#print axioms Longest.Rules.fixed_work
#print axioms Longest.Rules.preserved_small
#print axioms Longest.Rules.Greedy.unique
#print axioms Longest.Rules.length_eq
#print axioms Longest.Rules.excess
#print axioms Longest.Rules.optimal
#print axioms Longest.Rules.generalized
#print axioms Longest.Rules.conjecture_3_5
#print axioms Longest.Rules.shorten
#print axioms Longest.Rules.interval
#print axioms Longest.Rules.tribonacci_value
