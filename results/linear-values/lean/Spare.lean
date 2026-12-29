import Lines

/-! One move marks dots on the board or takes a positive number of coins. -/
namespace StoneValues.Linear.Coins
open Classical Graph
noncomputable section

open StoneValues.Pair

def step (e : Added) (p : State Dot) (n : Nat) (q : State Dot) (m : Nat) :=
  (turn (game e) p q ∧ m=n) ∨ (p=q ∧ m<n)

theorem smaller {e : Added} {p q : State Dot} {n m : Nat}
    (s : step e p n q m) : fuel q+m<fuel p+n := by
  rcases s with ⟨u,rfl⟩|⟨rfl,u⟩
  · have := less u; omega
  · omega

def loses (e : Added) (p : State Dot) (n : Nat) : Prop :=
  ∀ q m, step e p n q m → ¬loses e q m
termination_by fuel p+n
decreasing_by exact smaller (by assumption)

theorem equal (e : Added) (p : State Dot) (n : Nat) :
    loses e p n ↔ weight (game e) p=n := by
  induction len : fuel p+n using Nat.strongRecOn generalizing p n with
  | ind t ih =>
    have rho {q m} (s : step e p n q m) : loses e q m ↔ weight (game e) q=m :=
      ih _ (len ▸ smaller s) q m rfl
    rw [loses]
    constructor
    · intro h
      apply Nat.le_antisymm
      · apply Nat.le_of_not_gt; intro r
        obtain ⟨q,v,u⟩ := (rated (game e) p).2 n r
        have a : step e p n q n := .inl ⟨v,rfl⟩
        exact h q n a ((rho a).mpr u)
      · apply Nat.le_of_not_gt; intro r
        have a : step e p n p (weight (game e) p) := .inr ⟨rfl,r⟩
        exact h _ _ a ((rho a).mpr rfl)
    · intro v q m s y
      have z := (rho s).mp y
      rcases s with ⟨u,rfl⟩|⟨rfl,u⟩
      · exact (rated _ _).1 ⟨q,u,z.trans v.symm⟩
      · omega

def works (e : Added) (coins : Nat) := loses e none coins

theorem testCoins (e : Added) (coins : Nat) : works e coins ↔ (game e).value=coins :=
  equal _ _ _

end
end StoneValues.Linear.Coins
