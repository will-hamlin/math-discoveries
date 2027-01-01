import Third

namespace DigitLaw

set_option maxHeartbeats 600000 in
theorem control : top (gap (0+1) (2+2)) (2+2+1) = 16 := by
  rw [gap_total 0 2 1 (by decide)]
  decide

end DigitLaw

#print axioms DigitLaw.quotient
#print axioms DigitLaw.block
#print axioms DigitLaw.trim_top
#print axioms DigitLaw.first
#print axioms DigitLaw.matching
#print axioms DigitLaw.totals
#print axioms DigitLaw.generating
#print axioms DigitLaw.plain_after
#print axioms DigitLaw.normalizer
#print axioms DigitLaw.casoratian
#print axioms DigitLaw.exposed
#print axioms DigitLaw.gap_total
#print axioms DigitLaw.zero_total
#print axioms DigitLaw.normalized_error
#print axioms DigitLaw.skipped
#print axioms DigitLaw.telescope
#print axioms DigitLaw.third
#print axioms DigitLaw.third_bound
#print axioms DigitLaw.control
