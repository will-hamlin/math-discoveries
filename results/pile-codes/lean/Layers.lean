import High

/-! A few dominant piles above an arbitrary collection of small ones.
For targets of the form 2^k − 1, a single odd pile identifies the answer. -/
namespace PileCodes
open Classical
noncomputable section

variable {x y z : List Nat} {a b h k m n v : Nat}

/-- The first k entries are listed in descending order. No hypotheses
on the rest of the list. -/
def Towers : Nat → List Nat → Prop
  | 0, _ => True
  | _+1, [] => False
  | j+1, n::x => x.sum<n ∧ Towers j x

def Loose : Nat → List Nat → Prop
  | 0, _ => True
  | _+1, [] => False
  | j+1, n::x => x.sum≤n ∧ Loose j x

def Pattern : Nat → List Nat → Prop
  | 0, x => odds x=0
  | _+1, [] => False
  | j+1, n::x => n%2=(if j=0 then 1 else 0) ∧ Pattern j x

theorem relax_pick (s : Towers k x) (p : Pick x y) : Loose k y := by
  induction k generalizing x y with
  | zero => trivial
  | succ k ih =>
    cases x with
    | nil => cases s
    | cons n x =>
      obtain ⟨m,z,rfl,t,d⟩ := pick_cases p
      rw [Towers] at s
      have l := within t
      exact ⟨by omega,ih s.2 t⟩

theorem depth (s : Loose k x) : g x / 2^k = g (x.drop k) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    cases x with
    | nil => cases s
    | cons n x =>
      rw [Loose] at s
      rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul, halve x n s.1]
      exact ih s.2

theorem pattern_odds (u : Pattern (k+1) x) : odds x=1 := by
  induction k generalizing x with
  | zero =>
    cases x with
    | nil => cases u
    | cons n x => simp [Pattern] at u; rw [odds,u.1,u.2]
  | succ k ih =>
    cases x with
    | nil => cases u
    | cons n x =>
      rw [Pattern] at u
      simp only [odds,u.1,ih u.2, Nat.succ_ne_zero, if_false, Nat.zero_add]

theorem ones (s : Loose k x) : g x+1=2^k ↔ Pattern k x := by
  induction k generalizing x with
  | zero => simpa [Pattern] using zero x
  | succ k ih =>
    cases x with
    | nil => cases s
    | cons n x =>
      rw [Loose] at s
      rw [Nat.pow_succ,Pattern]
      have v := halve x n s.1
      specialize ih s.2
      cases k with
      | zero =>
        have a := zero (n::x)
        rw [odds] at a
        simp only [Pattern,Nat.pow_zero,if_true] at *
        omega
      | succ k =>
        simp only [Nat.succ_ne_zero,if_false]
        have d := counts x
        constructor
        · intro e
          have p := ih.mp (by omega)
          have t := pattern_odds p
          have u := exact_tail t s.1
          exact ⟨by omega,p⟩
        · rintro ⟨b,p⟩
          have a := ih.mpr p
          have t := pattern_odds p
          have u := exact_tail t s.1
          omega

theorem lower_nonzero (s : Towers k x) (p : 0<odds (x.drop k)) : 2^k ≤ g x := by
  have d := depth (relax_pick s (.inl rfl))
  have a := zero (x.drop k)
  apply Nat.le_of_not_gt; intro u
  rw [Nat.div_eq_of_lt u] at d
  omega

end
end PileCodes
