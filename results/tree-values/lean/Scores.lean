import Splits

/-! A three-bit table indexed by the free count and the set of small
branch sizes. Seven means at least seven. -/
namespace StoneValues.Six

def packed : Nat → Nat
  | 0 => 0x1ac688
  | 1 => 0x1feb18
  | 2 => 0x1ffd48
  | 3 => 0x1fffd0
  | 4 => 0x1ffe88
  | 5 => 0x1fffd8
  | 6 => 0x1ff8c8
  | 7 => 0x1fff50
  | 8 => 0x1ff688
  | 9 => 0x1fff18
  | 10 => 0x1ffb08
  | 11 => 0x1fff90
  | 12 => 0x1f5888
  | 13 => 0x1ffd58
  | 14 => 0x1ffec8
  | 15 => 0x1fffd0
  | 16 => 0x1fc688
  | 17 => 0x1ffb18
  | 18 => 0x1ffd48
  | 19 => 0x1fffd0
  | 20 => 0x1fea88
  | 21 => 0x1fff98
  | 22 => 0x1ff8c8
  | 23 => 0x1fffd0
  | 24 => 0x1f5688
  | 25 => 0x1ffd18
  | 26 => 0x1fff08
  | 27 => 0x1fffd0
  | 28 => 0x1ff888
  | 29 => 0x1fffd8
  | 30 => 0x1ffac8
  | 31 => 0x1fff90
  | 32 => 0x1ec688
  | 33 => 0x1feb18
  | 34 => 0x1ffd48
  | 35 => 0x1fffd0
  | 36 => 0x1ffc88
  | 37 => 0x1fffd8
  | 38 => 0x1ff8c8
  | 39 => 0x1fff50
  | 40 => 0x1fe688
  | 41 => 0x1fff18
  | 42 => 0x1ffb08
  | 43 => 0x1fffd0
  | 44 => 0x1fd888
  | 45 => 0x1fff58
  | 46 => 0x1ffcc8
  | 47 => 0x1fffd0
  | 48 => 0x1f4688
  | 49 => 0x1ffb18
  | 50 => 0x1fff48
  | 51 => 0x1fffd0
  | 52 => 0x1ffa88
  | 53 => 0x1fffd8
  | 54 => 0x1ff8c8
  | 55 => 0x1fff90
  | 56 => 0x1fd688
  | 57 => 0x1fff18
  | 58 => 0x1ffd08
  | 59 => 0x1fffd0
  | 60 => 0x1fe888
  | 61 => 0x1fff98
  | 62 => 0x1ffac8
  | 63 => 0x1fffd0
  | _ => 0

def bits : List Nat → Nat
  | [] => 0
  | a::xs => (1 <<< (a-1)) ||| bits xs

def atSix (xs : List Nat) (f : Nat) :=
  if f≤6 then (packed (bits xs) >>> (3*f)) &&& 7 else 7

def candidates (xs : List Nat) (f : Nat) :=
  (splits xs).flatMap fun p =>
    (List.range (if p.2=[] then f else f+1)).map fun t => atSix p.1 (t+p.2.sum)

def mark : List Nat → Nat
  | [] => 0
  | z::l => (1 <<< z) ||| mark l

def Good (xs : List Nat) (f : Nat) : Prop :=
  let v := atSix xs f
  let m := mark (candidates xs f)
  (v≤6 → m.testBit v=false) ∧ ∀ t : Fin 7, t.val<v → m.testBit t.val=true

instance (xs : List Nat) (f : Nat) : Decidable (Good xs f) := by
  unfold Good
  infer_instance

def complete := ∀ p ∈ splits six, ∀ f : Fin 7, Good p.1 f.val

instance : Decidable complete := by
  unfold complete
  infer_instance

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem verified : complete := by decide +kernel

end StoneValues.Six
