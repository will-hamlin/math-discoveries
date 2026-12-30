import Seven
import Mex

/-! With six bank coins the three boards have just one win, no win and just one win. -/
namespace ThreePiles

variable {a b c i j u v x y z : Nat}

variable {k t : Nat}

def Move (a b c k x y z t : Nat) :=
  (Step a b c x y z ∧ t=k) ∨ (x=a ∧ y=b ∧ z=c ∧ t<k)

def WinMove (a b c k x y z t : Nat) := Move a b c k x y z t ∧ label x y z=t

theorem down (m : Move a b c k x y z t) : x+y+z+t<a+b+c+k := by
  unfold Move Step at m
  omega

theorem breaks (e : label a b c=k) (p : Move a b c k x y z t) : label x y z≠t := by
  rcases p with ⟨m,rfl⟩ | ⟨rfl,rfl,rfl,h⟩
  · exact e ▸ (correct a b c).1 _ _ _ m
  · omega

theorem restore (e : label a b c≠k) : ∃ x y z t, WinMove a b c k x y z t := by
  by_cases v : label a b c<k
  · exact ⟨a,b,c,_,.inr ⟨rfl,rfl,rfl,v⟩,rfl⟩
  obtain ⟨x,y,z,m,w⟩ := (correct a b c).2 k (by omega)
  exact ⟨x,y,z,k,.inl ⟨m,rfl⟩,w⟩

open Classical in
noncomputable def loses (a b c k : Nat) : Prop :=
  ∀ x y z t, ∀ _ : Move a b c k x y z t, ¬loses x y z t
termination_by a+b+c+k
decreasing_by exact down (by assumption)

theorem balance (a b c k : Nat) : loses a b c k ↔ label a b c=k := by
  induction e : a+b+c+k using Nat.strongRecOn generalizing a b c k with
  | ind n ih =>
    rw [loses]
    have win {x y z t} (m : Move a b c k x y z t) :
        loses x y z t ↔ label x y z=t :=
      ih _ (Nat.lt_of_lt_of_eq (down m) e) _ _ _ _ rfl
    constructor
    · intro b
      apply Classical.byContradiction; intro u
      obtain ⟨x,y,z,t,m,r⟩ := restore u
      exact b _ _ _ _ m ((win m).mpr r)
    · intro h x y z t m u
      exact breaks h m ((win m).mp u)

theorem wins (a b c k x y z t : Nat) :
    WinMove a b c k x y z t ↔ Move a b c k x y z t ∧ loses x y z t := by
  rw [balance]
  rfl

theorem near_six (ab : a<b) (oa : a%2=1) (eb : b%2=0) (u : a+b-1≤c)
    (v : c≤a+b+1) (m : Step a b c x y z) (w : label x y z=6) :
    x=a ∧ y=b ∧ z=a+b ∧ c=a+b+1 := by
  have h := order x y z
  have q := (six h.1 h.2).mp ((sorted h.1 h.2).trans w)
  unfold Low Mid High at q
  unfold Step at m
  omega

theorem five_coins (ab : a<b) (oa : a%2=1) (eb : b%2=0) :
    WinMove a b (a+b-1) 6 x y z t ↔ x=a ∧ y=b ∧ z=a+b-1 ∧ t=1 := by
  have e := one ab oa eb
  constructor
  · rintro ⟨⟨m,rfl⟩|⟨rfl,rfl,rfl,v⟩,h⟩
    · have := near_six ab oa eb (Nat.le_refl _) (by omega) m h
      omega
    · exact ⟨rfl,rfl,rfl,by omega⟩
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    exact ⟨.inr ⟨rfl,rfl,rfl,by decide⟩,e⟩

theorem one_counter (ab : a<b) (oa : a%2=1) (eb : b%2=0) :
    WinMove a b (a+b+1) 6 x y z t ↔ x=a ∧ y=b ∧ z=a+b ∧ t=6 := by
  obtain ⟨_,e,f⟩ := change ab oa eb
  constructor
  · rintro ⟨⟨m,rfl⟩|⟨rfl,rfl,rfl,v⟩,h⟩
    · have := near_six ab oa eb (by omega) (Nat.le_refl _) m h
      omega
    · omega
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    exact ⟨.inl ⟨by unfold Step; omega,rfl⟩,e⟩

theorem no_win (ab : a<b) (oa : a%2=1) (eb : b%2=0) : loses a b (a+b) 6 :=
  (balance ..).mpr (change ab oa eb).2.1

end ThreePiles
