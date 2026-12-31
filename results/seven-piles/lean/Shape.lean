import Goal

namespace Seven
structure Row where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat
  deriving DecidableEq, Repr

def board (r : Row) (f : Nat) : Board :=
  ⟨r.a, r.a+r.b, r.a+r.b+r.c, r.a+r.b+r.c+r.d, r.a+r.b+r.c+r.d+r.e, f⟩

def mass (r : Row) := 5*r.a + 4*r.b + 3*r.c + 2*r.d + r.e

def single : List Row :=
  [⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨0,0,1,0,0⟩,⟨0,0,0,1,0⟩,⟨0,0,0,0,1⟩]
def double : List Row :=
  [⟨1,1,0,0,0⟩,⟨1,0,1,0,0⟩,⟨1,0,0,1,0⟩,⟨1,0,0,0,1⟩,
   ⟨0,1,1,0,0⟩,⟨0,1,0,1,0⟩,⟨0,1,0,0,1⟩,
   ⟨0,0,1,1,0⟩,⟨0,0,1,0,1⟩,⟨0,0,0,1,1⟩]

def ok (r m : Row) : Prop :=
  m.a ≤ r.a ∧ m.b ≤ r.b+m.a ∧ m.c ≤ r.c+m.b ∧ m.d ≤ r.d+m.c ∧ m.e ≤ r.e+m.d

instance (r m : Row) : Decidable (ok r m) := by unfold ok; infer_instance

def sub (r m : Row) : Row :=
  ⟨r.a-m.a, r.b+m.a-m.b, r.c+m.b-m.c, r.d+m.c-m.d, r.e+m.d-m.e⟩

/-- Codes 1 and 2 specify even and odd. Codes 3 and 4 share an
unknown starting parity, preserved and reversed respectively. -/
def tag (r : Row) : Nat :=
  if r.a%2=0 ∧ r.c%2=0 ∧ r.e%2=0 then 1 + r.d%2
  else if r.a%2=1 ∧ r.b=0 ∧ r.c=0 ∧ r.d=0 ∧ r.e%2=1 then 2
  else if r.a%2=1 ∧ r.c%2=1 ∧ r.e%2=1 then 3 + r.d%2
  else 0

def ends (r : Row) (m : Row) : Nat := if ok r m then tag (sub r m) else 0

def opposite (t : Nat) := if t%2=1 then t+1 else t-1

def parallel (m : Row) : Prop := m = ⟨0,1,1,0,0⟩ ∨ m = ⟨0,0,0,1,1⟩

instance (m : Row) : Decidable (parallel m) := by unfold parallel; infer_instance

def rowCheck (t : Nat) (child : Row → Nat) (b d : Nat) : Bool :=
  if t = 0 then
    single.any (fun m => child m != 0) ||
    (double.any (fun m => child m == 1) && double.any (fun m => child m == 2))
  else
    single.all (fun m => child m == 0) &&
    double.all (fun m => child m == 0 ||
      (child m == opposite t && decide (t ≤ 2 ∨ parallel m))) &&
    (double.any (fun m => child m != 0) ||
      decide (t=1 ∧ b%2=0 ∧ d%2=0) || decide (3 ≤ t ∧ b=0 ∧ d=0))

def check (r : Row) := rowCheck (tag r) (ends r) r.b r.d

def valid (m : Row) (n : Nat) : Prop :=
  m.a≤1 ∧ m.b≤1 ∧ m.c≤1 ∧ m.d≤1 ∧ m.e≤1 ∧ m.a+m.b+m.c+m.d+m.e=n

theorem masks {m : Row} : (m ∈ single ↔ valid m 1) ∧ (m ∈ double ↔ valid m 2) := by
  have small : ∀ a b c d e : Fin 2,
      let p := Row.mk a.val b.val c.val d.val e.val
      (p ∈ single ↔ p.a+p.b+p.c+p.d+p.e=1) ∧
      (p ∈ double ↔ p.a+p.b+p.c+p.d+p.e=2) := by decide +kernel
  have pass : ∀ p ∈ single, valid p 1 := by
    simp only [single,List.mem_cons,List.not_mem_nil,or_false]
    rintro p (rfl|rfl|rfl|rfl|rfl) <;> unfold valid <;> decide
  have pass' : ∀ p ∈ double, valid p 2 := by
    simp only [double,List.mem_cons,List.not_mem_nil,or_false]
    rintro p (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> unfold valid <;> decide
  refine ⟨⟨pass m,?_⟩,⟨pass' m,?_⟩⟩
  · rintro ⟨a,b,c,d,e,n⟩
    exact (small ⟨m.a,by omega⟩ ⟨m.b,by omega⟩ ⟨m.c,by omega⟩
      ⟨m.d,by omega⟩ ⟨m.e,by omega⟩).1.mpr n
  · rintro ⟨a,b,c,d,e,n⟩
    exact (small ⟨m.a,by omega⟩ ⟨m.b,by omega⟩ ⟨m.c,by omega⟩
      ⟨m.d,by omega⟩ ⟨m.e,by omega⟩).2.mpr n

end Seven
