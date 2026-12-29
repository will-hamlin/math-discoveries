import Least

namespace Rings.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 144000
set_option exponentiation.threshold 65536

def word7 : Nat := 0x4810210201011100a00011060000500014011002000011110020000600204204044644011001140010000010010020102000202044000050004401100220111142020a00a0000050200201014400a00020002900
theorem ring7 : check 7 674 word7 = true := rfl
theorem least7 : Least 7 674 := minimal ring7 rfl
#print axioms least7

end Rings.Packed
