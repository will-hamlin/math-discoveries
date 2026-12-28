import Cazenave.IntegerBoxes
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A rational lower bound on a three-dimensional integer box.
All prices and supplements are in thousandths. -/
namespace RadiusGap.Grid
open IntegerBoxes

inductive Axis
  | row | path | cap
  deriving DecidableEq

inductive Shape
  | tip | middle | near
  deriving DecidableEq

structure Price where
  lo : ℕ
  hi : ℕ
  q : ℕ
  A : ℕ
  C : ℕ
  addon : ℕ

def prices : ℕ → Price
  | 0 => ⟨2,2,1000,0,0,110⟩
  | 1 => ⟨3,3,1200,0,0,110⟩
  | 2 => ⟨4,4,1290,0,0,110⟩
  | 3 => ⟨5,5,1320,0,0,110⟩
  | 4 => ⟨6,6,1340,0,0,110⟩
  | 5 => ⟨7,12,1400,0,22,0⟩
  | 6 => ⟨13,60,1500,8,40,0⟩
  | 7 => ⟨61,190,1600,40,120,0⟩
  | _ => ⟨191,323,1600,65,180,0⟩

def domain (p : Price) : Box Axis
  | .row => (1,p.hi)
  | .path => (2,p.hi)
  | .cap => (p.lo,p.hi)

def Shape.e : Shape → ℕ
  | .tip => 1
  | _ => 2

def Price.sigma (p : Price) (n : ℕ) : ℕ :=
  if p.addon = 0 then 0 else if n ≤ 3 then p.addon else 150

def Shape.cost (k : Shape) (p : Price) : ℕ := if k = .near then p.C else p.A
def Shape.extra (k : Shape) (p : Price) (n : ℕ) : ℕ := if k = .near then p.sigma n else 0

def unit (a : ℕ) : ℚ := a / 1000
def floorRoot (a : ℕ) : ℕ := Nat.sqrt (a*1000000^2)
def down (a : ℕ) : ℚ := floorRoot a / 1000000
def up (a : ℕ) : ℚ := (floorRoot a + 1 : ℕ) / (1000000:ℚ)

def width : Shape → ℚ
  | .tip => up 2
  | .middle => 2
  | .near => 1 + up 2

structure Block where
  a : ℕ
  b : ℕ
  x : ℕ
  y : ℕ
  l : ℕ
  h : ℕ

def clip (k : Shape) (B : Box Axis) : Block :=
  let a := max (B .row).1 1
  let x := max (B .path).1 (k.e+1)
  let h := (B .cap).2
  ⟨a,min (B .row).2 h,x,min (B .path).2 h,max (max (B .cap).1 a) x,h⟩

namespace Block
variable (r : Block)

def base (p : Price) : ℚ :=
  2*down r.a - r.a/down r.l - unit p.q - (min 2 r.b:ℕ)*unit (p.sigma r.b)

def left : ℚ := max 1 (down r.l/up r.y)
def right : ℚ := up r.h/down r.x

def loss (k : Shape) : ℚ := width k/(down r.x + down k.e)

def bonus (p : Price) (k : Shape) : ℚ :=
  unit (k.extra p r.a) + unit (k.cost p) * max 1 ((r.a-3:ℕ) / ((r.y:ℚ)-k.e))

def gain (p : Price) (k : Shape) (z : ℚ) : ℚ :=
  r.base p / (min 4 r.b:ℕ) + 1/up r.h + (z-1)*2/up r.b - z*r.loss k + r.bonus p k

end Block

def test (p : Price) (k : Shape) (B : Box Axis) : Bool :=
  let r := clip k B
  if k.e < r.y ∧ r.l ≤ r.h then
    decide (0 ≤ r.base p ∧ 0 ≤ r.gain p k r.left ∧ 0 ≤ r.gain p k r.right)
  else true

end RadiusGap.Grid
