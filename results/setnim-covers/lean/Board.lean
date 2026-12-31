import Std

/-! Positions in SetNim. We allow any family of legal supports closed
under subsets and use the convention that a move must be nonempty.
A face of the corresponding simplicial complex is a legal support. -/

namespace SetNim

abbrev V (n : Nat) := Fin n → Nat
variable {n : Nat}

scoped instance : OfNat (V n) 0 := ⟨fun _ => 0⟩
scoped instance : OfNat (V n) 1 := ⟨fun _ => 1⟩
scoped instance : Add (V n) := ⟨fun x y i => x i + y i⟩
scoped instance : Sub (V n) := ⟨fun x y i => x i - y i⟩
scoped instance : LE (V n) := ⟨fun x y => ∀ i, x i ≤ y i⟩

variable {x y z d f : V n}

@[simp] theorem plus (x y : V n) (i : Fin n) : (x+y) i = x i + y i := rfl
@[simp] theorem minus (x y : V n) (i : Fin n) : (x-y) i = x i - y i := rfl
@[simp] theorem zero (i : Fin n) : (0 : V n) i = 0 := rfl
@[simp] theorem one (i : Fin n) : (1 : V n) i = 1 := rfl
@[simp] theorem add_zero (x : V n) : x+0=x := by funext i; simp
@[simp] theorem zero_add (x : V n) : 0+x=x := by funext i; simp
@[simp] theorem sub_self (x : V n) : x-x=0 := by funext i; simp
theorem assoc (x y z : V n) : x+y+z=x+(y+z) := by funext i; simp [Nat.add_assoc]
theorem comm (x y : V n) : x+y=y+x := by funext i; simp [Nat.add_comm]
theorem le_refl (x : V n) : x ≤ x := fun _ => Nat.le_refl _
theorem trans (h : x ≤ y) (k : y ≤ z) : x ≤ z := fun i => Nat.le_trans (h i) (k i)
theorem part (x y : V n) : x ≤ x+y := fun _ => Nat.le_add_right _ _
theorem rest (h : x ≤ y) : x + (y-x) = y := by
  funext i
  have := h i
  simp only [plus,minus]
  omega
theorem sub_add (x y : V n) : x+y-x=y := by funext i; simp
theorem sub_le (x y : V n) : x-y ≤ x := fun _ => Nat.sub_le _ _
theorem le_zero (h : x ≤ 0) : x = 0 := funext fun i => Nat.eq_zero_of_le_zero (h i)

def mass (x : V n) := ((List.finRange n).map x).sum

theorem mass_add (x y : V n) : mass (x+y) = mass x + mass y := by
  unfold mass
  induction List.finRange n with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons,List.sum_cons,plus,ih]
    omega

theorem coord (x : V n) (i) : x i ≤ mass x := by
  have bound (l : List (Fin n)) (h : i ∈ l) : x i ≤ (l.map x).sum := by
    induction l with
    | nil => cases h
    | cons j l ih =>
      simp only [List.map_cons,List.sum_cons]
      rcases List.mem_cons.mp h with e|e
      · subst j
        omega
      · have := ih e
        omega
  exact bound _ (List.mem_finRange i)

theorem pos (h : x ≠ 0) : 0 < mass x := by
  apply Nat.lt_of_not_ge
  intro k
  exact h (le_zero fun i => Nat.le_trans (coord x i) k)

theorem smaller (h : x ≤ y) (ne : x ≠ y) : mass x < mass y := by
  have u := rest h
  have v : y-x ≠ 0 := fun e => ne (by rw [e,add_zero] at u; exact u)
  have := pos v
  have t := mass_add x (y-x)
  rw [u] at t
  omega

def Box (r : Nat) (x : V n) := ∀ i, x i ≤ r
def Binary (x : V n) := Box 1 x

/-- Encode the legal supports, including the empty set. The field
`down` says that allowing a support also allows every sub-support. -/
structure Game (n : Nat) where
  face : V n → Prop
  empty : face 0
  down : ∀ {x y}, face x → (∀ i, y i ≠ 0 → x i ≠ 0) → face y

variable {g : Game n}

def Move (g : Game n) (x y : V n) := ∃ d, d ≠ 0 ∧ g.face d ∧ x = y+d

theorem Move.lt (m : Move g x y) : mass y < mass x := by
  obtain ⟨d,a,_,rfl⟩ := m
  rw [mass_add]
  have := pos a
  omega

theorem Move.add (m : Move g x y) (z : V n) : Move g (x+z) (y+z) := by
  obtain ⟨d,a,h,rfl⟩ := m
  exact ⟨d,a,h,by rw [assoc,assoc,comm d z]⟩

def P (g : Game n) (x : V n) : Prop :=
  ∀ y, Move g x y → ¬ P g y
termination_by mass x
decreasing_by exact Move.lt (by assumption)

theorem apart (u : P g x) (v : P g y) : ¬ Move g x y := by
  rw [P] at u
  exact fun m => u y m v

theorem reply (h : ¬ P g x) : ∃ y, Move g x y ∧ P g y := by
  rw [P] at h
  exact Classical.byContradiction fun e =>
    h fun y m v => e ⟨y,m,v⟩

theorem origin (g : Game n) : P g 0 := by
  rw [P]
  intro y m
  have t := m.lt
  have q := mass_add (0 : V n) 0
  rw [add_zero] at q
  omega

/-- A kernel argument for an arbitrary proposed losing set. -/
theorem identify {S : V n → Prop}
    (safe : ∀ {x y}, S x → S y → ¬ Move g x y)
    (reach : ∀ {x}, ¬ S x → ∃ y, Move g x y ∧ S y) (x : V n) :
    P g x ↔ S x := by
  induction eq : mass x using Nat.strongRecOn generalizing x with
  | ind r ih =>
    constructor
    · intro p
      apply Classical.byContradiction
      intro h
      obtain ⟨y,m,v⟩ := reach h
      exact apart p ((ih _ (eq ▸ m.lt) y rfl).mpr v) m
    · intro p
      rw [P]
      intro y m v
      exact safe p ((ih _ (eq ▸ m.lt) y rfl).mp v) m

/-- A single step suffices since the equivalence can be iterated
forwards and backwards while every coordinate stays nonnegative. -/
def Invariant (g : Game n) (z : V n) :=
  z ≠ 0 ∧ Binary z ∧ ∀ x, P g (x+z) ↔ P g x

def copies (k : Nat) (z : V n) : V n := fun i => k * z i

theorem multiples (h : Invariant g z) (x : V n) (k : Nat) :
    P g (x+copies k z) ↔ P g x := by
  induction k with
  | zero =>
    have t : copies 0 z = 0 := by funext i; simp [copies]
    rw [t,add_zero]
  | succ k ih =>
    have t : copies (k+1) z = copies k z + z := by funext i; simp [copies,Nat.succ_mul]
    rw [t,← assoc,h.2.2,ih]

end SetNim
