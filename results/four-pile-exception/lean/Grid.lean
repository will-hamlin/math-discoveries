import Std

/-! Each coordinate has a guard digit 0. Bits for valid boards
have digits 1 through 24, 57, 68 and 94 in the four respective places. -/
namespace PileCodes
open Classical
noncomputable section

variable {x y z : List Nat} {a b h k m n v : Nat}

abbrev Quad := Nat × Nat × Nat × Nat

def addr (a b c d : Nat) : Nat := a+25*b+1450*c+100050*d

def offset (p : Quad) := addr p.1 p.2.1 p.2.2.1 p.2.2.2

def deltas : List Quad :=
  [(1,0,0,0),
   (0,1,0,0),
   (1,1,0,0),
   (0,0,1,0),
   (1,0,1,0),
   (0,1,1,0),
   (1,1,1,0),
   (0,0,0,1),
   (1,0,0,1),
   (0,1,0,1),
   (1,1,0,1),
   (0,0,1,1),
   (1,0,1,1),
   (0,1,1,1),
   (1,1,1,1)]

def fan (w : Nat) : List Quad → Nat
  | [] => 0
  | p::ps => (w <<< offset p) ||| fan w ps

def shifted (w : Nat) := fan w deltas

def tiles (stride base : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => (base ||| tiles stride base n) <<< stride

def A : Nat := 33554430
def B := tiles 25 A 57
def C := tiles 1450 B 68
def grid := tiles 100050 C 94

def rest (r s : Nat) := r &&& shifted s

def check : Nat → List Nat → Bool
  | _, [] => true
  | r, s::ss => (s == r ^^^ rest r s) && check (r ^^^ s) ss

def index (a b c d : Nat) := addr (a+1) (b+1) (c+1) (d+1)

def corner (p : Quad) := addr (16-p.1) (39-p.2.1) (57-p.2.2.1) (65-p.2.2.2)

def query : List Nat → Nat → Nat
  | [], _ => 16
  | s::ss, j => if s.testBit j then 0 else query ss j+1

end
end PileCodes
