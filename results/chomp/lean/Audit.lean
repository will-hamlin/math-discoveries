import Majority
import Reach

/-!
Read the conclusions without relying on an informal interpretation of the
count. The lists run through each valid second row exactly once.
-/

namespace Four
open PrefixCount

example (a : Nat) (h : 3 ≤ a) :
    2 * total (a+1) (fun c => (choices a c c (a+1)).length) <
      total (a+1) (fun c => (interval c (a+1)).length) := by
  rw [all_prefixes]
  exact majority h

example (a : Nat) (h : 3 ≤ a) :
    2 * total (a-2) (fun i => (choices a (i+1) (i+2) a).length) <
      total (a-2) (fun i => (interval (i+2) a).length) := by
  rw [strict_prefixes]
  exact strict_majority h

example (n : Nat) (hc : 0 < n) :
    ¬ ∃ d ≤ n, Losing (3*n+1) (3*n) n d := never_extends _ hc

end Four

#print axioms Four.staircase
#print axioms Four.first_unique
#print axioms Four.second_unique
#print axioms Four.third_unique
#print axioms Four.fourth_unique
#print axioms Four.never_extends
#print axioms Four.all_large
#print axioms Four.seven
#print axioms Four.by_second
#print axioms Four.by_last_sharp
#print axioms Four.baseline
#print axioms Four.all_prefixes
#print axioms Four.strict_prefixes
#print axioms Four.extension_bound
#print axioms Four.strict_bound
#print axioms Four.majority
#print axioms Four.strict_majority
#print axioms Four.reach
#print axioms Four.too_long
#print axioms Four.scaled
