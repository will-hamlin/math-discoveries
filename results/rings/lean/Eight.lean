import Least

namespace Rings.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 144000
set_option exponentiation.threshold 65536

def word8 : Nat := 0x480028800080088000880000001400011001010040000111004000110100401010000010001050044450040004000001400
theorem ring8 : check 8 398 word8 = true := rfl
theorem least8 : Least 8 398 := minimal ring8 rfl
#print axioms least8

end Rings.Packed
