import Std

/-! Graphical Nim on a star with s short spokes and a path of n edges.
The disjoint pieces left by a cut can be played independently. -/
namespace StarKayles

inductive Board
  | star (s n : Nat)
  | pair (a b : Board)
open Board

def edges : Board → Nat
  | star s n => s+n
  | pair a b => edges a + edges b

/-- A move at the center cuts just spokes, or the first path edge
and possibly some spokes. Elsewhere it cuts one edge or two adjacent
edges on the path. Cutting the first edge alone has two descriptions. -/
inductive Move : Board → Board → Prop
  | spokes {s n r} (h : r < s) : Move (star s n) (star r n)
  | detach {s n r j} (h : r ≤ s) (e : j+1 = n) :
      Move (star s n) (pair (star r 0) (star 0 j))
  | cut {s n i j d} (h : d=1 ∨ d=2) (e : i+j+d=n) :
      Move (star s n) (pair (star s i) (star 0 j))
  | left {a b c} (h : Move a c) : Move (pair a b) (pair c b)
  | right {a b c} (h : Move b c) : Move (pair a b) (pair a c)

variable {a b c : Board}

theorem Move.fewer (h : Move a b) : edges b < edges a := by
  induction h <;> simp only [edges] <;> omega

def Loss (a : Board) : Prop :=
  ∀ b, Move a b → ¬Loss b
termination_by edges a
decreasing_by exact Move.fewer (by assumption)

abbrev Row := Nat → Nat → Nat

def score (g : Row) : Board → Nat
  | star s n => g s n
  | pair x y => score g x ^^^ score g y

def accepts (g : Row) (s n z : Nat) : Prop :=
  (∃ r, r<s ∧ g r n=z) ∨
  (∃ r j, r≤s ∧ j+1=n ∧ (g r 0 ^^^ g 0 j)=z) ∨
  (∃ i j d, (d=1 ∨ d=2) ∧ i+j+d=n ∧ (g s i ^^^ g 0 j)=z)

theorem accepts_iff {g : Row} {s n z : Nat} :
    accepts g s n z ↔ ∃ b, Move (star s n) b ∧ score g b=z := by
  constructor
  · rintro (⟨r,h,e⟩|⟨r,j,h,t,e⟩|⟨i,j,d,h,t,e⟩)
    · exact ⟨_,.spokes h,e⟩
    · exact ⟨_,.detach h t,e⟩
    · exact ⟨_,.cut h t,e⟩
  · rintro ⟨b,h,u⟩
    cases h with
    | spokes h => exact .inl ⟨_,h,u⟩
    | detach h e => exact .inr (.inl ⟨_,_,h,e,u⟩)
    | cut h e => exact .inr (.inr ⟨_,_,_,h,e,u⟩)

/-- With two independent game components, to reach a smaller total
it suffices to lower the value of at least one of the two components. -/
theorem lower {x y z : Nat} (h : z < x ^^^ y) :
    z ^^^ y < x ∨ z ^^^ x < y := by
  have dx : (z ^^^ y)/2 = z/2 ^^^ y/2 := Nat.xor_div_two
  have dy : (z ^^^ x)/2 = z/2 ^^^ x/2 := Nat.xor_div_two
  have dz : (x ^^^ y)/2 = x/2 ^^^ y/2 := Nat.xor_div_two
  by_cases u : z/2 < x/2 ^^^ y/2
  · have r := lower u
    omega
  · have e : z/2 = x/2 ^^^ y/2 := by omega
    have a : (z ^^^ y)/2 = x/2 := by rw [dx,e,Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]
    have b : (z ^^^ x)/2 = y/2 := by
      rw [dy,e,Nat.xor_comm (x/2),Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]
    have s : (x ^^^ y)%2 = 1 := by omega
    have m := Nat.xor_mod_two_eq_one.mp s
    have v := @Nat.xor_mod_two_eq_one z y
    have w := @Nat.xor_mod_two_eq_one z x
    omega
termination_by x+y
decreasing_by
  have r : x≠0 ∨ y≠0 := by
    by_cases t : x=0
    · right
      intro e
      simp [t,e] at h
    · exact .inl t
  omega

def Mex (P : Nat → Prop) (x : Nat) : Prop := (¬P x) ∧ ∀ z, z<x → P z
def Rated (g : Row) (a : Board) := Mex (fun z => ∃ b, Move a b ∧ score g b=z) (score g a)

theorem combine {g : Row} (l : Rated g a) (r : Rated g b) : Rated g (pair a b) := by
  constructor
  · rintro ⟨v,h,e⟩
    cases h with
    | left t =>
      simp only [score] at e
      have k := congrArg (fun u => u ^^^ score g b) e
      simp only [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero] at k
      exact l.1 ⟨_,t,k⟩
    | right t =>
      simp only [score] at e
      have k := congrArg (fun u => score g a ^^^ u) e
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

def Small (k : Nat) : Board → Prop
  | star s n => s≤k ∨ n=0
  | pair x y => Small k x ∧ Small k y

theorem Move.stays {k : Nat} (h : Move a b) (s : Small k a) : Small k b := by
  induction h with
  | spokes _ | detach _ _ | cut _ _ =>
    simp only [Small] at *
    omega
  | left _ ih => exact ⟨ih s.1,s.2⟩
  | right _ ih => exact ⟨s.1,ih s.2⟩

def Correct (g : Row) (k : Nat) :=
  ∀ s n, (s≤k ∨ n=0) → Mex (accepts g s n) (g s n)

theorem rated {g : Row} {k : Nat} (hc : Correct g k) (hs : Small k a) : Rated g a := by
  induction a with
  | star s n =>
    have v := hc s n hs
    exact ⟨fun h => v.1 (accepts_iff.mpr h), fun _ h => accepts_iff.mp (v.2 _ h)⟩
  | pair a b l r => exact combine (l hs.1) (r hs.2)

theorem zero_iff {g : Row} {k : Nat} (hc : Correct g k) (hs : Small k a) :
    Loss a ↔ score g a = 0 := by
  induction he : edges a using Nat.strongRecOn generalizing a with
  | ind n ih =>
    have recstep {b} (t : Move a b) : Loss b ↔ score g b=0 :=
      ih _ (he ▸ t.fewer) (t.stays hs) rfl
    have p := rated hc hs
    rw [Loss]
    constructor
    · intro l
      apply Classical.byContradiction
      intro ne
      obtain ⟨b,t,e⟩ := p.2 0 (Nat.pos_of_ne_zero ne)
      exact l _ t ((recstep t).mpr e)
    · intro e b t v
      exact p.1 ⟨_,t,((recstep t).mp v).trans e.symm⟩

end StarKayles
