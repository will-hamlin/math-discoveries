import Tally

/-! Counting winning first moves in the game with a separate bank.
The two branches of Move are mutually exclusive. -/
namespace PileCodes
open Classical
noncomputable section

variable {x y z : List Nat} {a b h k m n v : Nat}

def Move (x : List Nat) (b : Nat) (y : List Nat) (a : Nat) :=
  (Step x y ∧ a=b) ∨ (x=y ∧ a<b)

theorem goes_down (p : Move x b y a) : y.sum+a<x.sum+b := by
  rcases p with ⟨t,rfl⟩|⟨rfl,e⟩
  · have := down t; omega
  · omega

def loses (x : List Nat) (b : Nat) : Prop :=
  ∀ y a, ∀ _ : Move x b y a, ¬loses y a
termination_by x.sum+b
decreasing_by exact goes_down (by assumption)

theorem balance (x : List Nat) (b : Nat) : loses x b ↔ g x=b := by
  induction e : x.sum+b using Nat.strongRecOn generalizing x b with
  | ind n ih =>
    rw [loses]
    have w {y a} (m : Move x b y a) : loses y a ↔ g y=a :=
      ih _ (Nat.lt_of_lt_of_eq (goes_down m) e) _ _ rfl
    constructor
    · intro h
      by_cases l : g x<b
      · have m : Move x b x (g x) := .inr ⟨rfl,l⟩
        exact False.elim (h _ _ m ((w m).mpr rfl))
      by_cases r : b<g x
      · obtain ⟨y,p,u⟩ := opt r
        have m : Move x b y b := .inl ⟨p,rfl⟩
        exact False.elim (h _ _ m ((w m).mpr u))
      omega
    · intro h y a m u
      have q := (w m).mp u
      rcases m with ⟨p,rfl⟩|⟨rfl,l⟩
      · exact diff p (q.trans h.symm)
      · omega

def Wins (x : List Nat) (b : Nat) (y : List Nat) (a : Nat) :=
  Move x b y a ∧ loses y a

theorem bank_move (x : List Nat) (b a : Nat) :
    Wins x b x a ↔ a=g x ∧ a<b := by
  unfold Wins Move
  rw [balance]
  have d : ¬Step x x := fun t => Nat.lt_irrefl _ (down t)
  simp [d,eq_comm, and_comm]

theorem pile_move (x y : List Nat) (b : Nat) :
    Wins x b y b ↔ Step x y ∧ g y=b := by
  simp [Wins,Move,balance]

/-- The bank contributes exactly one move when its value is larger.
The tally tests the literal game for each labeled pile selection. -/
def winCount (x : List Nat) (b : Nat) :=
  tally x (fun y => if Wins x b y b then 1 else 0) + if g x<b then 1 else 0

theorem count (x : List Nat) (b : Nat) :
    winCount x b+(if g x=b then 1 else 0) = ways x b+(if g x<b then 1 else 0) := by
  have d : ways x b =
      tally x (fun y => if Wins x b y b then 1 else 0) +
      tally x (fun y => if y=x then (if g x=b then 1 else 0) else 0) := by
    rw [← tally_add]
    apply tally_ext
    intro y p
    rw [pile_move]
    rcases p with rfl | h
    · have m : ¬Step x x := fun t => Nat.lt_irrefl _ (down t)
      simp [m]
    · have t : y≠x := by intro e; subst y; exact Nat.lt_irrefl _ (down h)
      simp [t,h]
  unfold winCount
  rw [d]
  by_cases v : g x=b
  · simp only [if_pos v, tally_eq, if_pos (show Pick x x from .inl rfl)]
    omega
  · simp [v,tally_none]

theorem count_lower (s : Towers k x) (o : 0<odds (x.drop k)) (v : b<2^k) :
    winCount x b=1 := by
  have d := lower_nonzero s o
  have a := count x b
  rw [blocks s, Nat.div_eq_of_lt v, ways_zero, if_neg (show g x≠b by omega),
      if_neg (show ¬g x<b by omega)] at a
  omega

theorem shot (s : Towers k x) (o : 0<odds (x.drop k)) (v : b+1=2^k) :
    Wins x b y a ↔ y=aim k x ∧ a=b := by
  have d := lower_nonzero s o
  unfold Wins
  rw [balance]
  constructor
  · rintro ⟨(⟨p,rfl⟩|⟨rfl,t⟩),h⟩
    · exact ⟨(aim_iff s (.inr p)).mp (by omega),rfl⟩
    · omega
  · rintro ⟨rfl,rfl⟩
    have p := aim_pick k x
    have h := (aim_iff s p).mpr rfl
    refine ⟨.inl ⟨?_,rfl⟩,by omega⟩
    rcases p with e|e
    · rw [← e] at h; omega
    · exact e

end
end PileCodes
