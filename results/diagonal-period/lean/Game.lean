import Std

/-! Normal play on pairs of nonnegative integers. P means the player to
move loses. A subtraction vector is represented by the difference of
the two boards. Positive total excludes a pass. -/
namespace Lines
set_option maxHeartbeats 1800000

abbrev Point := Nat × Nat
abbrev Rules := List Point

def move (S : Rules) (x y : Point) : Prop :=
  ∃ a b : Nat, (a,b) ∈ S ∧ 0<a+b ∧ x.1=y.1+a ∧ x.2=y.2+b

def P (S : Rules) (x : Point) : Prop :=
  ∀ y, move S x y → ¬P S y
termination_by x.1+x.2
decreasing_by
  rename_i h
  obtain ⟨a,b,_,p,u,v⟩ := h
  omega

/-- The required k moves (j,2j) and any additional moves in
[1,k] × [2,2k]. -/
structure Family (k : Nat) (S : Rules) : Prop where
  pos : 1≤k
  includeAll : ∀ j : Nat, 1≤j → j≤k → (j,2*j) ∈ S
  bounds : ∀ a b : Nat, (a,b) ∈ S → 1≤a ∧ a≤k ∧ 2≤b ∧ b≤2*k

def H (x : Point) := min x.1 (x.2/2)

theorem step {k : Nat} {S : Rules} (f : Family k S)
    {x y : Point} (m : move S x y) : H y<H x ∧ H x≤H y+k := by
  obtain ⟨a,b,g,_,u,v⟩ := m
  have := f.bounds a b g
  unfold H;omega

theorem realize {k : Nat} {S : Rules} (f : Family k S) (x : Point)
    (j : Nat) (l : 1≤j) (u : j≤k) (q : j≤H x) :
    ∃ y,move S x y ∧ H x=H y+j := by
  unfold H at q
  refine ⟨(x.1-j,x.2-2*j),⟨j,2*j,f.includeAll j l u,by omega,?_,?_⟩,?_⟩
  all_goals simp only [H];omega

theorem separate {d x y : Nat} (u : d ∣ x) (v : d ∣ y)
    (l : y<x) (h : x<y+d) : False := by
  have := Nat.le_of_dvd (show 0<x-y by omega) (Nat.dvd_sub u v)
  omega

theorem result {k : Nat} {S : Rules} (f : Family k S) (x : Point) :
    P S x ↔ k+1 ∣ H x := by
  induction e : H x using Nat.strongRecOn generalizing x with
  | ind n ih =>
    rw [P]
    rw [← e] at ih ⊢
    constructor
    · intro g
      let j := H x%(k+1)
      by_cases z : j=0
      · exact Nat.dvd_of_mod_eq_zero z
      have p : j<k+1 := Nat.mod_lt _ (by omega)
      have r : j+(k+1)*(H x/(k+1))=H x := Nat.mod_add_div _ _
      obtain ⟨y,m,t⟩ := realize f x j (by omega) (by omega) (by omega)
      have q : k+1 ∣ H y := ⟨H x/(k+1),by omega⟩
      exact False.elim (g y m ((ih (H y) (by omega) y rfl).mpr q))
    · intro g y m q
      obtain ⟨l,h⟩ := step f m
      exact separate g ((ih (H y) l y rfl).mp q) l (by omega)

theorem single : Family 1 [(1,2)] := by
  constructor
  · decide
  · intro j l u;rw [show j=1 by omega];decide
  · intro a b e;simp at e;omega

/-- A variant with choices and nonparallel moves. -/
def three : Rules := [(1,2),(1,3),(2,4)]

theorem branching : Family 2 three := by
  constructor
  · decide
  · intro j l u;rcases (show j=1 ∨ j=2 by omega) with rfl|rfl <;> decide
  · intro a b e;simp [three] at e;omega

end Lines
