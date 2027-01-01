import Grundy
namespace PairGame
set_option maxHeartbeats 2300000

def option (a B : Nat) (x : Board) (s : Nat) (y : Board) (u : Nat) :=
  (Move a B x y ∧ u=s) ∨ (y=x ∧ u<s)

/-- Direct recursive losing predicate. The separate pile permits any
positive removal. It cannot be used on a red-and-blue turn. -/
def Loss (a B : Nat) (x : Board) (s : Nat) : Prop :=
  ∀ y u,option a B x s y u → ¬Loss a B y u
termination_by total x+s
decreasing_by
  rename_i m
  rcases m with ⟨g,l⟩|⟨rfl,l⟩
  · unfold Move at g;omega
  · omega

theorem gold {a B : Nat} (h : Valid a B) (x : Board) (s : Nat) :
    Loss a B x s ↔ G a B x=s := by
  have law := formula h
  induction e : total x+s using Nat.strongRecOn generalizing x s with
  | ind n ih =>
    rw [Loss]
    constructor
    · intro p
      rcases Nat.lt_trichotomy (G a B x) s with l|l|l
      · have j := (ih _ (show total x+G a B x<n by omega) x _ rfl).mpr rfl
        exact False.elim (p x _ (.inr ⟨rfl,l⟩) j)
      · exact l
      · obtain ⟨y,m,q⟩ := law.2 x s l
        have j := (ih _ (show total y+s<n by unfold Move at m;omega) y _ rfl).mpr q
        exact False.elim (p y _ (.inl ⟨m,rfl⟩) j)
    · intro z y u m g
      rcases m with ⟨f,rfl⟩|⟨rfl,l⟩
      · have j := (ih _ (show total y+u<n by unfold Move at f;omega) y _ rfl).mp g
        exact law.1 x y f (z.trans j.symm)
      · have j := (ih _ (show total y+u<n by omega) y _ rfl).mp g
        omega

theorem same {a B : Nat} (h : Valid a B) (x : Board) (s : Nat) :
    Loss a B (add a B x) s ↔ Loss a B x s := by
  rw [gold h,gold h,shift h]

theorem never {a B s : Nat} (h : Valid a B) (v : (a+1)*B≤s) (x : Board) :
    ¬Loss a B x s := by
  rw [gold h]
  have := upper h x
  omega

theorem all_sizes {a B s : Nat} (h : Valid a B) :
    (∃ x,Loss a B x s) ↔ s<(a+1)*B := by
  constructor
  · rintro ⟨x,w⟩
    rw [← (gold h x s).mp w];exact upper h x
  · intro j
    let x : Board := (a*B,B-1)
    have d : G a B x+1=(a+1)*B := maximal h
    rcases Nat.eq_or_lt_of_le (show s≤G a B x by omega) with q|q
    · exact ⟨x,(gold h x s).mpr q.symm⟩
    obtain ⟨y,_,g⟩ := (formula h).2 x _ q
    exact ⟨y,(gold h y s).mpr g⟩

theorem sample (s : Nat) : Loss 2 3 (1002,1025) s ↔ s=7 := by
  rw [gold (a:=2) (B:=3) ⟨by decide,by decide⟩]
  have ans : G 2 3 (1002,1025)=7 := by decide +kernel
  omega

theorem eight (s : Nat) : Loss 2 3 (6,2) s ↔ s=8 := by
  rw [gold (a:=2) (B:=3) ⟨by decide,by decide⟩]
  have ans : G 2 3 (6,2)=8 := by decide +kernel
  omega

end PairGame
