import Window

-- With B=29, the block size is 32 and the residue of 53 is 21.
theorem Auxiliary.example_29 : Auxiliary.threshold 29 53 = 11 := by decide

#print axioms Auxiliary.spec
#print axioms Auxiliary.plain
#print axioms Auxiliary.top
#print axioms Auxiliary.strict
#print axioms Auxiliary.below
#print axioms Auxiliary.near
#print axioms Auxiliary.conjecture3
#print axioms Auxiliary.power_drop
#print axioms Auxiliary.sharp
#print axioms Auxiliary.one_test
#print axioms Auxiliary.example_29
