import Trace

namespace Seven.Clock
set_option maxHeartbeats 1400000

/-- For an optimal move from an odd value, the lower bound prevents
a failure to lift a single decrement at a tied top. -/
theorem lift_best {x y : Board} {g : Nat} (ord : x.f≤g) (limit : 2*D x≤weight x+g)
    (m : moore x y) (e : D x=D y+1) (p : D x%2=1) :
    ∃ h, exactTwo x g y h := by
  by_cases a : x.f<g
  · exact lift m a
  have q := lower y m.1.2.1
  unfold moore at m
  have t := m.1.2.2.2.2.2.2.2
  unfold unit at t
  rcases m.2 with h|h
  · exact ⟨g-1,m.1,by unfold unit; omega⟩
  exact ⟨g,m.1,by unfold unit; omega⟩

theorem uncapped (x : Board) (g : Nat) (s : ordered x) (ord : x.f≤g)
    (limit : 2*D x≤weight x+g) : R x g=D x := by
  induction eq : weight x+g using Nat.strongRecOn generalizing x g with
  | ind n ih =>
    have sub {y : Board} {h : Nat} (m : exactTwo x g y h) (small : D y<D x) :
        R y h=D y := by
      have q := m.2.2.2.2
      exact ih _ (by omega) y h m.1.2.1 m.2.2.1 (by omega) rfl
    have bound := cut x g s ord
    by_cases a : D x%2=0
    · by_cases z : R x g=0
      · by_cases b : D x=0
        · omega
        have : 0<x.f := by
          have := (game moore weight lessMoore x).isLt
          change D x<weight x+1 at this
          simp only [weight,ordered] at this s
          omega
        have := can_move s ord this
        omega
      obtain ⟨_,⟨y,h,m,rfl⟩,t⟩ := (re x g).next (by omega)
      have q := (dm x).delay a _ ⟨y,proj m,rfl⟩
      have b := sub m q.2
      omega
    obtain ⟨_,⟨y,m,rfl⟩,t⟩ := (dm x).next (by omega)
    obtain ⟨h,w⟩ := lift_best ord limit m t (by omega)
    have b := sub w (by omega)
    by_cases r : R x g%2=0
    · have := (re x g).delay r _ ⟨y,h,w,rfl⟩; omega
    have := (re x g).hurry (by omega) _ ⟨y,h,w,rfl⟩ (by omega)
    omega

theorem capped (x : Board) (g : Nat) (s : ordered x) (ord : x.f≤g)
    (limit : weight x+g<2*D x) :
    (weight x+g-1)/2≤R x g ∧ R x g≤(weight x+g)/2 := by
  have := cut x g s ord
  have b := r_limit x g
  omega

theorem error_exact {y : Board} {t k : Nat} (sy : ordered y) (st : y.f≤t)
    (p : Shift y t) (u : weight y+t=2*k) (x : Board) (g : Nat)
    (s : ordered x) (ord : x.f≤g) :
    R (plus x y) (g+t)+D x=R x g+D (plus x y) := by
  have big : (plus x y).f ≤ g+t := by simp only [plus]; omega
  have wt := add_wt x y
  have h := shadow sy st p u x s
  have a := add_ord s sy
  by_cases c : 2*D x≤weight x+g
  · rw [uncapped x g s ord c,uncapped _ _ a big (by omega)]
    omega
  have d := h.2.2 (by unfold floorD; omega)
  have lo := capped x g s ord (by omega)
  have hi := capped _ _ a big (by omega)
  have e := parity_k sy st p u
  have r := p x g s ord
  rw [r_loss,r_loss] at r
  omega

theorem diagnostic {y : Board} {t k : Nat} (sy : ordered y) (st : y.f≤t)
    (p : Shift y t) (u : weight y+t=2*k) (x : Board) (g : Nat)
    (s : ordered x) (ord : x.f≤g) (par : t%2=y.f%2) :
    R (plus x y) (g+t)=R x g+k ∨
      (D x=floorD x ∧ y.f+4≤t ∧ R (plus x y) (g+t)+2≤R x g+k ∧
       2*(R x g+k-R (plus x y) (g+t))≤t-y.f) := by
  have a := error_exact sy st p u x g s ord
  have b := lower x s
  have c := lower _ (add_ord s sy)
  have d := shadow sy st p u x s
  have e := parity_k sy st p u
  have m := add_wt x y
  have n : (plus x y).f=x.f+y.f := rfl
  unfold floorD at d ⊢
  omega

end Seven.Clock
