import Trace10

set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2097152

namespace Rings.Packed
def word10 : Nat := 0x1200000000000000000000000000000000008280028820400200002800002000000022020020028000028200200000002000000a0202800800080000000400000402000
theorem ring10 : check 10 540 word10 = true :=
  close 10 540 word10 trace10 (by decide) (at_one_false (by decide))
theorem least10 : Least 10 540 := minimal ring10 rfl

#print axioms least10
end Rings.Packed
