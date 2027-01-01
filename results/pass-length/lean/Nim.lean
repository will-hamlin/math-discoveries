import Height
namespace Pass.Nim

/-! A list element i denotes a nonempty pile containing i+1 counters.
The distinguished pile is given separately in ordinary units. -/
abbrev Piles := List Nat

def pile : Nat → Piles → Piles
  | 0,x => x
  | i+1,x => i::x

def mass : Piles → Nat
  | [] => 0
  | i::x => i+1+mass x

def peak : Piles → Nat
  | [] => 0
  | i::x => max (i+1) (peak x)

def one : Piles → List Piles
  | [] => []
  | i::x => pile i x :: (one x).map (List.cons i)

def two : Piles → List Piles
  | [] => []
  | i::x => (one x).map (pile i) ++ (two x).map (List.cons i)

@[simp] theorem mass_pile (n : Nat) (x : Piles) :
    mass (pile n x)=n+mass x := by cases n <;> simp [mass,pile]

@[simp] theorem peak_pile (n : Nat) (x : Piles) :
    peak (pile n x)=max n (peak x) := by cases n <;> simp [peak,pile]

theorem one_less {x y : Piles} (h : y ∈ one x) :
    mass y+1=mass x ∧ peak y≤peak x := by
  induction x generalizing y with
  | nil => simp [one] at h
  | cons i x ih =>
    simp only [one,List.mem_cons,List.mem_map] at h
    rcases h with rfl|⟨w,q,rfl⟩
    · simp only [mass_pile,peak_pile,mass,peak]; omega
    · have := ih q; simp only [mass,peak]; omega

theorem two_less {x y : Piles} (h : y ∈ two x) :
    mass y+2=mass x ∧ peak y≤peak x := by
  induction x generalizing y with
  | nil => simp [two] at h
  | cons i x ih =>
    simp only [two,List.mem_append,List.mem_map] at h
    rcases h with ⟨w,q,rfl⟩|⟨w,q,rfl⟩
    · have := one_less q; simp only [mass_pile,peak_pile,mass,peak]; omega
    · have := ih q; simp only [mass,peak]; omega

def nim : Arena Piles where
  joint x y := y ∈ one x
  alone x y := y ∈ two x
  rank := mass
  down := by
    intro x y h
    rcases h with h|h
    · have := one_less h; omega
    · have := two_less h; omega

noncomputable abbrev D (x : Piles) (n : Nat) := nim.D x n
noncomputable abbrev face (x : Piles) (p q : Nat) := D (pile p x) q

/-- The bound is sharp already with six piles. -/
def Target : Prop :=
  (∀ (x : Piles) (n : Nat), peak x≤n → mass x≤n+3 → D x (n+2)=D x n+2) ∧
  D [0,0,0,0,0] 1=4 ∧ D [0,0,0,0,0] 3=5

end Pass.Nim
