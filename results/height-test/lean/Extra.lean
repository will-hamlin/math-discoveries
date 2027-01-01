import Whole
namespace Heights
set_option maxHeartbeats 2200000
variable {ι : Type} (s : Scale ι) {C : Nat} (S : Rules s C) (I : Cover ι)

def combined (x : Board ι) (n : Nat) (y : Board ι) (m : Nat) :=
  (Move s S x y ∧ n=m) ∨ (x=y ∧ m<n)

def WithPile (s : Scale ι) {C : Nat} (S : Rules s C) (I : Cover ι) (x : Board ι) (n : Nat) : Prop :=
  ∀ y m,combined s S x n y m → ¬WithPile s S I y m
termination_by weight I.items x+n
decreasing_by
  rename_i g
  rcases g with ⟨p,rfl⟩|⟨rfl,t⟩
  · have := drops s S I p;omega
  · omega

theorem pile {d : Nat} (p : 0<d) (t : Check s (Loss s S I) d (C+1))
    (x : Board ι) (n : Nat) : WithPile s S I x n ↔ H s x%d=n := by
  have g := (full_game s S I p).mp t
  induction e : weight I.items x+n using Nat.strongRecOn generalizing x n with
  | ind k ih =>
    rw [WithPile]
    constructor
    · intro h
      rcases Nat.lt_trichotomy (H s x%d) n with l|l|l
      · have z := (ih _ (show weight I.items x+H s x%d<k by omega) x _ rfl).mpr rfl
        exact False.elim (h x _ (.inr ⟨rfl,l⟩) z)
      · exact l
      · obtain ⟨y,m,b⟩ := g.2 x _ l
        have := drops s S I m
        have z := (ih _ (show weight I.items y+n<k by omega) y _ rfl).mpr b
        exact False.elim (h y _ (.inl ⟨m,rfl⟩) z)
    · intro l y m w z
      rcases w with ⟨u,rfl⟩|⟨rfl,u⟩
      · have := drops s S I u
        have b := (ih _ (show weight I.items y+n<k by omega) y _ rfl).mp z
        exact g.1 x y u (l.trans b.symm)
      · have b := (ih _ (show weight I.items x+m<k by omega) x _ rfl).mp z
        omega

end Heights
