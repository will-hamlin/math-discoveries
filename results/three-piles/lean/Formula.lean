import Std

/-! A constant number of arithmetic operations, independent of the pile sizes. -/
namespace ThreePiles
/-- A = a mod 2, B = b mod 2. I = c-b, J = b-a are recorded
by their positivity flags and parities. U is the positive part of a+b-c,
V records 3a-b-c shifted by one and clipped to [0,6]. -/
def table (A B small I i J j U u V r : Nat) : Nat :=
  if U=0 then
    (if A=0 then 2*B else 6-2*B) +
      (if J=0 ∧ A=1 ∧ small=3 then 1-r else r)
  else if u=1 then
    if j=1 then 1
    else if V>2 then 2
    else if V<2 then 3
    else if i=1 then 2
    else if U=1 ∧ I=0 then 3
    else 4
  else if u=3 then
    if j=0 then 1 else if V>1 then 2 else 3
  else if u=0 then
    if i=1 then (if V>1 then 4 else 5) - j
    else if j=0 then 0 else if V>1 then 3 else 2
  else
    if i=1 then (if V>1 then 3 else 4) + j
    else if j=0 then 0
    else if V=0 then 2
    else if (V=1 ∨ V=5) ∧ ¬(U=2 ∧ I=0) then 5
    else 4

def value (a b c : Nat) : Nat :=
  table (a%2) (b%2) (min a 3) (min (c-b) 1) ((c-b)%2)
    (min (b-a) 1) ((b-a)%2) (min (a+b-c) 3) ((a+b-c)%4)
    (min (3*a+1-(b+c)) 6) ((c-(a+b))%2)

theorem small_value (a b c : Nat) : value a b c < 8 := by
  unfold value table
  split <;> repeat' first | omega | split

/-- Name a move by its three decrements, each 0 or 1. Keep sorted
representatives, decreasing earlier copies first in a tie. -/
def allowed (a b c p q r : Nat) :=
  p≤a ∧ q≤b ∧ r≤c ∧ a-p≤b-q ∧ b-q≤c-r

instance (a b c p q r : Nat) : Decidable (allowed a b c p q r) := by
  unfold allowed
  infer_instance

def entry (a b c p q r : Nat) : Nat :=
  if allowed a b c p q r then value (a-p) (b-q) (c-r) else 8

abbrev shifts : List (Nat × Nat × Nat) :=
  [(1,0,0),(0,1,0),(0,0,1),(1,1,0),(1,0,1),(0,1,1),(1,1,1)]

def options (a b c : Nat) :=
  shifts.map fun (p,q,r) => entry a b c p q r

def check (a b c : Nat) : Bool :=
  let v := value a b c
  let xs := options a b c
  !xs.contains v && (List.range v).all xs.contains

example : check 1 2 4 = true := by decide +kernel
example : value 2 3 3 = 4 := by decide +kernel
example : value 3 3 6 = 5 := by decide +kernel

end ThreePiles
