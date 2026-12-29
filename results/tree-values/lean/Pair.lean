import Game

/-! Two independent LinkStones boards. On a turn play in exactly one.
An unopened board still requires its one-stone opening. -/
namespace StoneValues.Pair
open Graph
noncomputable section
variable {V W : Type}

abbrev State (V : Type) := Option (SetOf V)
def turn (E : Graph V) : State V → State V → Prop
  | _, none => False
  | none, some q => ∃ x, q=single x
  | some p, some q => E.Move p q

def weight [Covered V] (E : Graph V) : State V → Nat
  | none => E.value
  | some p => E.score p

def fuel [Covered V] : State V → Nat
  | none => size (fun _ => True : SetOf V)+1
  | some p => left p

def plays (E : Graph V) (F : Graph W) (p : State V) (q : State W)
    (r : State V) (s : State W) :=
  (turn E p r ∧ q=s) ∨ (turn F q s ∧ p=r)

variable [Covered V] [Covered W] {E : Graph V} {F : Graph W}
variable {p r : State V} {q s : State W}

theorem less (h : turn E p r) : fuel r<fuel p := by
  cases r with
  | none => cases p <;> contradiction
  | some a =>
    cases p with
    | none =>
      have t := monotone (P:=vacant a) (Q:=fun _ => True) (fun _ _ => trivial)
      exact Nat.lt_succ_of_le t
    | some b => exact lowers h

theorem used (h : plays E F p q r s) : fuel r+fuel s<fuel p+fuel q := by
  rcases h with ⟨m,rfl⟩|⟨m,rfl⟩
  · have := less m; omega
  · have := less m; omega

theorem rated (E : Graph V) (p : State V) :
    Mex (fun z => ∃ r, turn E p r ∧ weight E r=z) (weight E p) := by
  cases p with
  | none =>
    have u := opening E
    constructor
    · rintro ⟨_|a,t,f⟩
      · contradiction
      · obtain ⟨x,rfl⟩ := t
        exact u.1 ⟨x,f⟩
    · intro z e
      obtain ⟨x,b⟩ := u.2 _ e
      exact ⟨some (single x),⟨x,rfl⟩,b⟩
  | some a =>
    have u := rule E a
    constructor
    · rintro ⟨_|b,t,f⟩
      · contradiction
      · exact u.1 ⟨b,t,f⟩
    · intro z e
      obtain ⟨b,t,f⟩ := u.2 _ e
      exact ⟨some b,t,f⟩

def loss2 {V W : Type} [Covered V] [Covered W] (E : Graph V) (F : Graph W)
    (p : State V) (q : State W) : Prop :=
  ∀ r s, plays E F p q r s → ¬loss2 E F r s
termination_by fuel p+fuel q
decreasing_by exact used (by assumption)

theorem balance (E : Graph V) (F : Graph W) (p : State V) (q : State W) :
    loss2 E F p q ↔ weight E p=weight F q := by
  induction len : fuel p+fuel q using Nat.strongRecOn generalizing p q with
  | ind n ih =>
    have step {r s} (h : plays E F p q r s) : loss2 E F r s ↔ weight E r=weight F s :=
      ih _ (len ▸ used h) r s rfl
    rw [loss2]
    constructor
    · intro h
      apply Nat.le_antisymm
      · apply Nat.le_of_not_gt
        intro t
        obtain ⟨r,u,e⟩ := (rated E p).2 _ t
        have m : plays E F p q r q := .inl ⟨u,rfl⟩
        exact h _ _ m ((step m).mpr e)
      · apply Nat.le_of_not_gt
        intro t
        obtain ⟨s,u,e⟩ := (rated F q).2 _ t
        have m : plays E F p q p s := .inr ⟨u,rfl⟩
        exact h _ _ m ((step m).mpr e.symm)
    · intro a r s h t
      have b := (step h).mp t
      rcases h with ⟨m,rfl⟩|⟨m,rfl⟩
      · exact (rated E p).1 ⟨_,m,b.trans a.symm⟩
      · exact (rated F q).1 ⟨_,m,b.symm.trans a⟩

/-- Identify each opening by the side of the board and the chosen dot. -/
def Wins (E : Graph V) (F : Graph W) : Sum V W → Prop
  | .inl x => loss2 E F (some (single x)) none
  | .inr y => loss2 E F none (some (single y))

theorem left_wins (E : Graph V) (F : Graph W) (x : V) :
    Wins E F (.inl x) ↔ E.score (single x)=F.value := balance _ _ _ _

theorem right_wins (E : Graph V) (F : Graph W) (y : W) :
    Wins E F (.inr y) ↔ F.score (single y)=E.value :=
  (balance E F none (some (single y))).trans eq_comm

end
end StoneValues.Pair
