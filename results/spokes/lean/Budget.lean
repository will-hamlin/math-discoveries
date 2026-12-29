import Value

/-! The upper bound uses the height of the ordinary game. For the
lower bound only paths consisting entirely of nonjoint edges count. -/
namespace Spokes

def Height (R : Rules) (k : Nat) (rank : Nat → Nat) : Prop :=
  ∀ i, i≤k → ∀ j, j<i → R.edge i j → rank j<rank i

def Cost (R : Rules) (k : Nat) (rank : Nat → Nat) : Prop :=
  ∀ i, i≤k → ∀ j, j<i → R.edge i j → ¬R.joint i j → rank j<rank i

variable {g : Values} {R : Rules} {k i : Nat} {rank : Nat → Nat}

theorem at_most (h : Good R g k) (ht : Height R k rank) (hi : i≤k) (s : Nat) :
    g i s≤s+rank i := by
  induction len : i+s using Nat.strongRecOn generalizing i s with
  | ind n ih =>
    by_cases a : g i s≤s+rank i
    · exact a
    rcases (h i hi s).2 (s+rank i) (by omega) with ⟨t,b,e⟩|⟨j,t,b,l,c,e⟩
    · have := ih (i+t) (by omega) hi t rfl
      omega
    · have := ih (j+t) (by omega) (by omega : j≤k) t rfl
      have := ht i hi j b l
      omega

theorem at_least (h : Good R g k) (ht : Cost R k rank) (hi : i≤k) (s : Nat) :
    s≤g i s+rank i := by
  induction s generalizing i with
  | zero => omega
  | succ s ih =>
    by_cases a : g i s<g i (s+1)
    · have := ih hi
      omega
    have ne : g i s≠g i (s+1) := fun e => Nat.ne_of_lt (Nat.lt_succ_self s) (distinct h hi e)
    obtain ⟨j,hj,e,b,v⟩ := obstruction h hi (by omega : s<s+1) (by omega)
    have := ih (show j≤k by omega)
    have := ht _ hi _ hj e b
    omega

/-- Distinct missing values have to fit alongside a long initial
segment of distinct actual values. At most rank i can be missing. -/
theorem omissions (h : Good R g k) (ht : Height R k rank) (hi : i≤k)
    (f : Nat → Nat) (m : Nat)
    (missing : ∀ j, j<m → ∀ t, f j≠g i t)
    (inj : ∀ j, j<m → ∀ l, l<m → f j=f l → j=l) : m≤rank i := by
  obtain ⟨b,big⟩ := bounded_list f m
  let mix := fun t => if t<m then f t else g i (t-m)
  have e : m+b≤b+rank i := by
    apply count mix
    · intro t l
      unfold mix
      split
      · have := big t (by omega)
        omega
      · have := at_most h ht hi (t-m)
        omega
    · intro t l u b eq
      unfold mix at eq
      split at eq <;> split at eq
      · exact inj _ (by assumption) _ (by assumption) eq
      · exact False.elim (missing _ (by assumption) _ eq)
      · exact False.elim (missing _ (by assumption) _ eq.symm)
      · have := distinct h hi eq
        omega
  omega

end Spokes
