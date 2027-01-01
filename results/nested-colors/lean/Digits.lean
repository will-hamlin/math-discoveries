import Side
namespace Nested.Side
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

/-! Three bits per state. Values 0 through 4 give the unique losing
side-pile size. A 5 records that no side pile of size ≤ 4 loses.
The recurrence, rather than this description, certifies the data. -/
def word : Nat → Nat
  | 4 => 0xaeaaa9a60a2b8ea6ad569aa9a68a2b8ea6a946c360a68a238ea6a946822311aa238ea6a946822311a8d18ea6a946822311a8d1688
  | 5 => 0x15daaab4d360a2d71da9ab6ab69aad34da28b5c76a6ad28db0db05368a2c71da9ab4a36822c62c6a8b1c76a6ad28da08b18b1ab1a31da9ab4a36822c62c6ac68c688
  | 6 => 0x2bb6aaada69b60a2dae3b6a6adb55b69aada69b68a2dae3b6a6ada51b6c36d829b68a2d8e3b6a6ada51b6822d8c5b1aa2d8e3b6a6ada51b6822d8c5b1ab63463b6a6ada51b6822d8c5b1ab6346c688
  | 7 => 0x576daaab6d34db60a2db5c76da9ab6daadb69aadb4d36da28b6d71db6a6adb4a36db0db6c14db68a2db1c76da9ab6d28db6822db18b6c6a8b6c71db6a6adb4a36da08b6c62db1ab6c68c76da9ab6d28db6822db18b6c6adb1a36c688
  | 8 => 0xaedb6aaadb69a6db60a2db6b8edb6a6adb6d56db69aadb69a6db68a2db6b8edb6a6adb6946db6c36db60a6db68a2db638edb6a6adb6946db6822db6316db1aa2db638edb6a6adb6946db6822db6316db1ab6d8d18edb6a6adb6946db6822db6316db1ab6d8d1b6c688
  | _ => 0

def digit (k : Nat) (x : Trio) : Nat :=
  (word k >>> (3*((x.red*7+x.green)*k+x.blue))) &&& 7

def valid (k : Nat) (x : Trio) : Bool :=
  let t := digit k x
  let options := (children k x).map (digit k)
  (decide (5≤t) || !options.contains t) &&
    (List.range t).all (fun i => options.contains i)

def test (k : Nat) := (stateList 5 7 k).all (valid k)

end Nested.Side
