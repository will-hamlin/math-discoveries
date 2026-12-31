import Std

/-! Six piles. The canonical representative of a move decreases the selected
members of each tied block from left to right. -/
namespace Six

structure Board where
  w : Nat
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat
  deriving DecidableEq, Repr

def sorted (x : Board) : Prop :=
  x.w ≤ x.a ∧ x.a ≤ x.b ∧ x.b ≤ x.c ∧ x.c ≤ x.d ∧ x.d ≤ x.e

def total (x : Board) : Nat := x.w + x.a + x.b + x.c + x.d + x.e

def unitDrop (n m : Nat) : Prop := m ≤ n ∧ n ≤ m + 1

def step (x y : Board) : Prop :=
  sorted x ∧ sorted y ∧
  unitDrop x.w y.w ∧ unitDrop x.a y.a ∧ unitDrop x.b y.b ∧
  unitDrop x.c y.c ∧ unitDrop x.d y.d ∧ unitDrop x.e y.e ∧
  total x = total y + 3

def losing (x : Board) : Prop :=
  ∀ y : Board, step x y → ¬ losing y
termination_by total x
decreasing_by
  unfold step at *
  omega

def shift (x : Board) : Board :=
  ⟨x.w, x.a, x.b, x.c + 2, x.d + 2, x.e + 2⟩

/-- Chikin et al., INTEGERS 21, G4, p. 7. Both residue classes. -/
def Conjecture : Prop :=
  ∀ x : Board, sorted x → (total x % 3 = 0 ∨ total x % 3 = 1) →
    (losing x ↔ losing (shift x))

end Six
