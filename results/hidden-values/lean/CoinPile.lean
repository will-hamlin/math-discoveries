import Locks

/-! Beside the board one may reduce a separate coin pile on any turn. -/
namespace StoneValues.HiddenGame
open Classical Graph
noncomputable section


variable {V : Type} [Covered V]

def Turn (E : Graph V) (p : SetOf V) (n : Nat) (q : SetOf V) (m : Nat) :=
  (E.Move p q ∧ m=n) ∨ (p=q ∧ m<n)

theorem down {E : Graph V} {p q : SetOf V} {n m : Nat}
    (t : Turn E p n q m) : left q+m < left p+n := by
  rcases t with ⟨a,rfl⟩|⟨rfl,u⟩
  · have := lowers a; omega
  · omega

def lost {V : Type} [Covered V] (E : Graph V) (p : SetOf V) (n : Nat) : Prop :=
  ∀ q m, Turn E p n q m → ¬lost E q m
termination_by left p+n
decreasing_by exact down (by assumption)

theorem same_value (E : Graph V) (p : SetOf V) (n : Nat) :
    lost E p n ↔ E.score p=n := by
  induction eq : left p+n using Nat.strongRecOn generalizing p n with
  | ind k ih =>
    have result (q m) (t : Turn E p n q m) : lost E q m ↔ E.score q=m :=
      ih _ (eq ▸ down t) q m rfl
    rw [lost]
    constructor
    · intro h
      by_cases l : n<E.score p
      · obtain ⟨q,t,u⟩ := (rule _ _).2 n l
        have v : Turn E p n q n := .inl ⟨t,rfl⟩
        exact (h _ _ v ((result _ _ v).mpr u)).elim
      · apply Nat.le_antisymm (by omega)
        apply Nat.le_of_not_gt; intro r
        have v : Turn E p n p (E.score p) := .inr ⟨rfl,r⟩
        exact h _ _ v ((result _ _ v).mpr rfl)
    · intro e q m t y
      have u := (result _ _ t).mp y
      rcases t with ⟨s,rfl⟩|⟨rfl,w⟩
      · exact changes s (u.trans e.symm)
      · omega

def Wins (E : Graph V) (p : SetOf V) (n : Nat) (q : SetOf V) (m : Nat) :=
  Turn E p n q m ∧ lost E q m


end
end StoneValues.HiddenGame
