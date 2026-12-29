import Powers

/-! A player marks dots or takes any positive number of coins on a turn. -/
namespace StoneValues.Thin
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

theorem select_dot {E : Graph V} {p : SetOf V} {n : Nat} (u : n<E.score p)
    (q : SetOf V) (m : Nat) : Wins E p n q m ↔ E.Move p q ∧ E.score q=n ∧ m=n := by
  unfold Wins
  rw [same_value]
  constructor
  · rintro ⟨(⟨s,rfl⟩|⟨rfl,t⟩),a⟩
    · exact ⟨s,a,rfl⟩
    · omega
  · rintro ⟨s,e,rfl⟩
    exact ⟨.inl ⟨s,rfl⟩,e⟩

theorem all_coins {E : Graph V} {u : V} {d : Nat} (a : Perfect E u d)
    {n : Nat} (t : n+1<2^d) :
    ∃ q, ∀ r m, Wins E (single u) n r m ↔ r=q ∧ m=n := by
  obtain ⟨q,g,v,w⟩ := unique a n t
  have h : n<E.score (single u) := by have := a.2.2.2.2; omega
  refine ⟨q,fun r m => ?_⟩
  rw [select_dot h]
  exact ⟨fun b => ⟨w _ b.1 b.2.1,b.2.2⟩,by rintro ⟨rfl,rfl⟩; exact ⟨g,v,rfl⟩⟩

end
end StoneValues.Thin
