import Least

namespace Rings.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 144000
set_option exponentiation.threshold 65536

def word1 : Nat := 0x4
theorem ring1 : check 1 3 word1 = true := rfl
theorem least1 : Least 1 3 := minimal ring1 rfl
#print axioms least1

def word2 : Nat := 0x49
theorem ring2 : check 2 10 word2 = true := rfl
theorem least2 : Least 2 10 := minimal ring2 rfl
#print axioms least2

def word3 : Nat := 0x48a26
theorem ring3 : check 3 22 word3 = true := rfl
theorem least3 : Least 3 22 := minimal ring3 rfl
#print axioms least3

def word4 : Nat := 0x48222805850
theorem ring4 : check 4 46 word4 = true := rfl
theorem least4 : Least 4 46 := minimal ring4 rfl
#print axioms least4

def word5 : Nat := 0x9028120
theorem ring5 : check 5 31 word5 = true := rfl
theorem least5 : Least 5 31 := minimal ring5 rfl
#print axioms least5

def word6 : Nat := 0x12105100240a00245001480142042000a024280081014022200280
theorem ring6 : check 6 216 word6 = true := rfl
theorem least6 : Least 6 216 := minimal ring6 rfl
#print axioms least6

end Rings.Packed
