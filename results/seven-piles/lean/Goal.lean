import Std

/-! Exact slow 2-Nim on seven piles and its Moore projection on six.
Tied piles are reduced from left to right to keep the output in order.
Dropping by one cannot reverse a pair of unequal piles. -/
namespace Seven

structure Board where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat
  f : Nat
  deriving DecidableEq, Repr

def ordered (x : Board) : Prop :=
  x.a ≤ x.b ∧ x.b ≤ x.c ∧ x.c ≤ x.d ∧ x.d ≤ x.e ∧ x.e ≤ x.f

def weight (x : Board) := x.a+x.b+x.c+x.d+x.e+x.f

def unit (x y : Nat) := y ≤ x ∧ x ≤ y+1

def drops (x y : Board) : Prop :=
  ordered x ∧ ordered y ∧
  unit x.a y.a ∧ unit x.b y.b ∧ unit x.c y.c ∧
  unit x.d y.d ∧ unit x.e y.e ∧ unit x.f y.f

def moore (x y : Board) : Prop :=
  drops x y ∧ (weight x = weight y + 1 ∨ weight x = weight y + 2)

def exactTwo (x : Board) (g : Nat) (y : Board) (h : Nat) : Prop :=
  drops x y ∧ x.f ≤ g ∧ y.f ≤ h ∧ unit g h ∧ weight x + g = weight y + h + 2

def loss (x : Board) : Prop :=
  ∀ y, moore x y → ¬ loss y
termination_by weight x
decreasing_by unfold moore at *; omega

def loss7 (x : Board) (g : Nat) : Prop :=
  ∀ y h, exactTwo x g y h → ¬ loss7 y h
termination_by weight x + g
decreasing_by unfold exactTwo at *; omega

def plus (x y : Board) : Board :=
  ⟨x.a+y.a,x.b+y.b,x.c+y.c,x.d+y.d,x.e+y.e,x.f+y.f⟩

def Shift (y : Board) (t : Nat) : Prop :=
  ∀ x g, ordered x → x.f ≤ g → (loss7 x g ↔ loss7 (plus x y) (g+t))

def MooreShift (y : Board) : Prop :=
  ∀ x, ordered x → (loss x ↔ loss (plus x y))

def FirstFour : Prop :=
  ∀ y t, ordered y → y.f ≤ t → Shift y t → y.a=y.d

def Large (x : Board) : Prop := x.a+x.b+x.c+x.d+x.e+2 ≤ x.f

def Fixed (x : Board) : Prop :=
  (x.a%2=0 ∧ x.b%2=x.c%2 ∧ x.d%2=x.e%2 ∧ x.f%2=(x.b+x.d)%2) ∨
  (x.a%2=1 ∧ x.a=x.d ∧ x.e%2=0 ∧ x.f%2=1)

def EvenCase : Prop :=
  ∀ x, ordered x → Large x → (x.a+x.b+x.c+x.d+x.e)%2=0 →
    (loss x ↔ Fixed x)

def Nonzero : Prop :=
  ∀ y t, ordered y → y.f ≤ t → Shift y t → t=0

end Seven
