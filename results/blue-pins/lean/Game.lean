import Traded

/-! The board rules and their normal-play interpretation, including
independent rows. A trade is available only on the marked row. -/
namespace BluePins
open StarKayles (Mex lower)

inductive Kind
  | path | painted | marked

inductive Board
  | row (k : Kind) (n : Nat)
  | heap (n : Nat)
  | pair (a b : Board)
open Board

def allowed : Kind → Nat → Prop
  | .painted => blue
  | .path | .marked => All

inductive Move : Board → Board → Prop
  | cut {k n i j d} (a : allowed k i) (h : d=1 ∨ d=2) (e : i+j+d=n) :
      Move (row k n) (pair (row k i) (row .path j))
  | trade {n t} (a : offer n) (h : t<16) : Move (row .marked n) (heap t)
  | take {n m} (h : m<n) : Move (heap n) (heap m)
  | left {a b c} (h : Move a c) : Move (pair a b) (pair c b)
  | right {a b c} (h : Move b c) : Move (pair a b) (pair a c)

def weight : Board → Nat
  | row _ n | heap n => n
  | pair a b => weight a + weight b

variable {a b : Board}

theorem Move.fewer (h : Move a b) : weight b < weight a := by
  induction h with
  | trade a _ =>
    have t := ((offer_iff _).mp a).1
    simp only [weight]
    omega
  | _ => simp only [weight] <;> omega

def Loss (a : Board) : Prop :=
  ∀ b, Move a b → ¬Loss b
termination_by weight a
decreasing_by exact Move.fewer (by assumption)

def score : Board → Nat
  | row .path n => K n
  | row .painted n => F n
  | row .marked n => G n
  | heap n => n
  | pair x y => score x ^^^ score y

def Rated (a : Board) := Mex (fun z => ∃ b, Move a b ∧ score b=z) (score a)

theorem combine (l : Rated a) (r : Rated b) : Rated (pair a b) := by
  constructor
  · rintro ⟨v,h,e⟩
    cases h with
    | left t =>
      simp only [score] at e
      have k := congrArg (fun u => u ^^^ score b) e
      simp only [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero] at k
      exact l.1 ⟨_,t,k⟩
    | right t =>
      simp only [score] at e
      have k := congrArg (fun u => score a ^^^ u) e
      simp only [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor] at k
      exact r.1 ⟨_,t,k⟩
  · intro z h
    simp only [score] at h
    rcases lower h with h|h
    · obtain ⟨v,t,e⟩ := l.2 _ h
      exact ⟨_,.left t,by simp only [score,e,Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]⟩
    · obtain ⟨v,t,e⟩ := r.2 _ h
      refine ⟨_,.right t,?_⟩
      simp only [score,e]
      rw [Nat.xor_comm,Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]

theorem rated (a : Board) : Rated a := by
  induction a with
  | pair _ _ l r => exact combine l r
  | heap n =>
    constructor
    · rintro ⟨_,h,e⟩
      cases h with
      | take h => simp only [score] at e; omega
    · exact fun z hz => ⟨heap z,.take hz,rfl⟩
  | row k n =>
    cases k with
    | path =>
      constructor
      · rintro ⟨_,h,e⟩
        cases h with
        | cut a t r => exact (ordinary n).1 ⟨_,_,_,a,t,r,e⟩
      · intro z hz
        obtain ⟨i,j,d,a,t,r,e⟩ := (ordinary n).2 z hz
        exact ⟨_,.cut a t r,e⟩
    | painted =>
      constructor
      · rintro ⟨_,h,e⟩
        cases h with
        | cut a t r => exact (colored n).1 ⟨_,_,_,a,t,r,e⟩
      · intro z hz
        obtain ⟨i,j,d,a,t,r,e⟩ := (colored n).2 z hz
        exact ⟨_,.cut a t r,e⟩
    | marked =>
      constructor
      · rintro ⟨_,h,e⟩
        cases h with
        | cut a t r => exact (traded n).1 (.inr ⟨_,_,_,a,t,r,e⟩)
        | trade a h =>
          have u : extra n _ := ⟨a,h⟩
          simp only [score] at e
          rw [e] at u
          exact (traded n).1 (.inl u)
      · intro z hz
        rcases (traded n).2 z hz with ⟨a,h⟩|⟨i,j,d,a,t,r,e⟩
        · exact ⟨_,.trade a h,rfl⟩
        · exact ⟨_,.cut a t r,e⟩

theorem zero_iff (a : Board) :
    Loss a ↔ score a = 0 := by
  induction he : weight a using Nat.strongRecOn generalizing a with
  | ind n ih =>
    have recstep {b} (t : Move a b) : Loss b ↔ score b=0 :=
      ih _ (he ▸ t.fewer) b rfl
    have p := rated a
    rw [Loss]
    constructor
    · intro l
      apply Classical.byContradiction
      intro ne
      obtain ⟨b,t,e⟩ := p.2 0 (Nat.pos_of_ne_zero ne)
      exact l _ t ((recstep t).mpr e)
    · intro e b t v
      exact p.1 ⟨_,t,((recstep t).mp v).trans e.symm⟩

end BluePins
