import Game

/-! A certificate for a three-row circular board. The first column f
is nonempty. The mask w tells which of the seats not reached by f
within its column can be reached from the last column. -/
open Chain
namespace Circular

def graph : Graph := [2,5,2]
def fringe (f p : Nat) := p ∖ₘ cover graph 0 f
def gap (p x : Nat) : Nat := if x = 0 ∨ x &&& p ≠ 0 then 0 else 1

structure Machine where
  bits : Nat
  table : Nat
  finals : Nat

def Machine.go (a : Machine) (i x : Nat) := (a.table >>> (a.bits * (8*i+x))) &&& (2^a.bits-1)
def Machine.fin (a : Machine) (i : Nat) : Bool := (a.finals >>> i) &&& 1 == 1

def Machine.read (a : Machine) : Nat → List Nat → Nat
  | i, [] => i
  | i, x::xs => a.read (a.go i x) xs

def Machine.yes (a : Machine) (i : Nat) (xs : List Nat) := a.fin (a.read i xs) = true

def choices (x : Nat) : List Nat := (List.range 8).filter fun y => decide (sub x y)
def ticket (a : Machine) (p x i y : Nat) := 8 * a.go i y + need graph p x y

structure State where
  p : Nat
  i : Nat
  b : Nat
  r : List Nat

def init (w : Nat) : State := ⟨w,0,0,[]⟩

def launch (a : Machine) (s : State) (x : Nat) :=
  ((choices x).filter fun y => x != y).map (ticket a s.p x s.i)

def carry (a : Machine) (s : State) (x : Nat) :=
  (s.r.filter fun t => decide (sub (t % 8) x)).flatMap fun t =>
    (choices x).map (ticket a s.p x (t / 8))

def step (a : Machine) (s : State) (x b : Nat) : State :=
  ⟨x,a.go s.i x,b,(launch a s x ++ carry a s x).filter fun t => t / 8 != 1⟩

def first (a : Machine) (f w : Nat) := step a (init w) f 0

def stamp : List Nat → Nat
  | [] => 0
  | t::ts => (1 <<< t) ||| stamp ts

def same (s t : State) : Bool :=
  s.p == t.p && s.i == t.i && s.b == t.b && stamp s.r == stamp t.r

def ending (a : Machine) (f : Nat) (s : State) :=
  s.r.any fun t => decide (sub (t % 8) f) && a.fin (t / 8)

inductive Book where
  | page (s : State)
  | join (u v : Book)

def Book.get : Book → Nat → State
  | .page s, _ => s
  | .join u v, i => if i%2 = 0 then u.get (i/2) else v.get (i/2)

def dest (d x : Nat) := (d >>> (24*x)) &&& 16777215

/-- Check the seam if the word ends now, and all possible next columns. -/
def check (a : Machine) (f w : Nat) (b : Book) (s : State) (d : Nat) : Bool :=
  (s.b + gap s.p f > 1 || fringe f s.p != w || a.fin s.i != ending a f s) &&
  (List.range 8).all fun x =>
    let j := s.b + gap s.p x
    if j ≤ 1 then same (step a s x j) (b.get (dest d x)) else true

def Ok (a : Machine) (f w : Nat) (b : Book) (s : State) := ∃ d, check a f w b s d = true

def Checked (a : Machine) (f w : Nat) (b : Book) : Book → Prop
  | .page s => Ok a f w b s
  | .join u v => Checked a f w b u ∧ Checked a f w b v

theorem check_page (a : Machine) (f w : Nat) (b : Book) (s : State) (d : Nat)
    (h : check a f w b s d = true) : Checked a f w b (.page s) := ⟨d,h⟩

theorem check_join (a : Machine) (f w : Nat) (b u v : Book)
    (h : Checked a f w b u) (k : Checked a f w b v) : Checked a f w b (.join u v) := ⟨h,k⟩

theorem Checked.get {a : Machine} {f w : Nat} {b t : Book} (h : Checked a f w b t) (i : Nat) :
    Ok a f w b (t.get i) := by
  induction t generalizing i with
  | page _ => exact h
  | join u v l r =>
    rw [Book.get]
    split
    · exact l h.1 _
    · exact r h.2 _

end Circular
