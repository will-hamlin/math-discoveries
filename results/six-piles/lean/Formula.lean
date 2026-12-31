import Std

/-! A constant number of integer operations. The inputs are the five successive
gaps after a leading zero. In particular the actual piles are the partial sums. -/
namespace Six

/-- Test for a losing position on the two specified residue classes. -/
def rule (a b c d h : Nat) : Bool :=
  let q := 2*a+b-d
  let x := b-(a+d)
  let p := if a%2 == 1 && b%2 == 0 then 3 else 0
  let active := (q-p)%2 == 1 &&
    (if h == 0 || decide (a+d+2*h ≤ b) then h%2 == 0
     else if x == 0 then (q-p)%6 == 1
     else x%4 == 1)
  if active then (a+c)%2 == 1 else a%2 == 0 && b%2 == 0 && c%2 == 0

/-- The total modulo three. -/
def rem3 (a b d h : Nat) : Nat := (2*a+b+2*d+h)%3

structure Pick where
  i : Nat
  j : Nat
  k : Nat
  l : Nat
  m : Nat
  deriving DecidableEq, Repr

def Pick.valid (p : Pick) : Prop :=
  p.i ≤ 1 ∧ p.j ≤ 1 ∧ p.k ≤ 1 ∧ p.l ≤ 1 ∧ p.m ≤ 1 ∧
  p.i + p.j + p.k + p.l + p.m = 3

def picks : List Pick :=
  [⟨1,1,1,0,0⟩, ⟨1,1,0,1,0⟩, ⟨1,1,0,0,1⟩, ⟨1,0,1,1,0⟩, ⟨1,0,1,0,1⟩,
   ⟨1,0,0,1,1⟩, ⟨0,1,1,1,0⟩, ⟨0,1,1,0,1⟩, ⟨0,1,0,1,1⟩, ⟨0,0,1,1,1⟩]

def allowed (a b c d h : Nat) (p : Pick) : Prop :=
  p.i ≤ a ∧ p.j ≤ b+p.i ∧ p.k ≤ c+p.j ∧ p.l ≤ d+p.k ∧ p.m ≤ h+p.l

instance (a b c d h : Nat) (p : Pick) : Decidable (allowed a b c d h p) := by
  unfold allowed
  infer_instance

def next (a b c d h : Nat) (p : Pick) : Bool :=
  rule (a-p.i) (b+p.i-p.j) (c+p.j-p.k) (d+p.k-p.l) (h+p.l-p.m)

def win (a b c d h : Nat) (p : Pick) : Bool :=
  decide (allowed a b c d h p) && next a b c d h p

def check (a b c d h : Nat) : Bool :=
  (rem3 a b d h == 2) || (rule a b c d h == !(picks.any (win a b c d h)))

instance (p : Pick) : Decidable p.valid := by
  unfold Pick.valid
  infer_instance

theorem mem_picks {p : Pick} : p ∈ picks ↔ p.valid := by
  constructor
  · have h : picks.all (fun v => decide v.valid) = true := by decide +kernel
    exact fun he => of_decide_eq_true (List.all_eq_true.mp h p he)
  · have h : ∀ i j k l m : Fin 2,
        i.val + j.val + k.val + l.val + m.val = 3 →
        Pick.mk i.val j.val k.val l.val m.val ∈ picks := by decide +kernel
    rintro ⟨hi,hj,hk,hl,hm,t⟩
    exact h ⟨p.i,by omega⟩ ⟨p.j,by omega⟩ ⟨p.k,by omega⟩ ⟨p.l,by omega⟩ ⟨p.m,by omega⟩ t

end Six
