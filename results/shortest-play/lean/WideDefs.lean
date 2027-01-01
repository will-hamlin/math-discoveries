import Suff
namespace Seven.Clock
set_option maxHeartbeats 1200000

def spread (x : Board) := x.c-x.b + (x.e-x.d)

def wide (x : Board) : Prop :=
  x.a=0 ∧ x.c%2=x.b%2 ∧ x.e%2=x.d%2 ∧ x.b+x.e≤x.f ∧
  (x.b+x.e+x.f)%2=0 ∧ spread x ≤ 2

def width (x : Board) := x.c+x.e+x.f

def reduces (r : Nat) (y : Board) : Prop :=
  ∃ z, moore y z ∧ wide z ∧ width z+2 ≤ r

end Seven.Clock
