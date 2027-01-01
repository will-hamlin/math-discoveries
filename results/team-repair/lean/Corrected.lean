import Bounds

namespace Longest.Rules

/-- A sufficient threshold. The team size d is independent of t. -/
def teamBound (r : Rules) (t d : Int) :=
  if t=r.c+2 then d*r.base*((d+2)*r.base+d)
  else d*r.base*(2*r.base+1)

theorem team_bound_general (r : Rules) {t d q : Int} (pd : 0 < d) (tt : r.c+2 ≤ t)
    (l : 0 ≤ q) (lo : q < t) (a : Board) (x : Good a) (units : r.teamBound t d ≤ a 0) :
    ¬r.Team (club t d q) a 0 := by
  intro u
  have h := r.rates
  unfold teamBound at units
  split at units
  · next e =>
    apply sufficient_few pd (by omega) l lo u x
    rw [show ((d*r.base+d)+(d*(d*r.base+d)+d*r.c))*r.base =
          d*r.base*((d+2)*r.base+d) by unfold base;grind]
    exact units
  · apply sufficient_many pd (by omega) l lo u x
    rw [show (d*r.base+d+d*r.base)*r.base = d*r.base*(2*r.base+1) by grind]
    exact units

theorem team_bound (r : Rules) {t d : Int} (pd : 0 < d) (tt : r.c+2 ≤ t) (n : Nat)
    (units : r.teamBound t d ≤ (n : Int)) :
    ∀ q, 0 ≤ q → q < t → ¬r.Team (club t d q) (start n) 0 := by
  intro q l lo
  exact team_bound_general r pd tt l lo _ (by intro i;unfold start dot;grind) units

theorem repaired (r : Rules) {t d : Int} (tt : r.c+2 ≤ t) (td : d=t-r.c) (n : Nat)
    (units : (if d=2 then 4*r.base*(2*r.base+1) else d*r.base*(2*r.base+1)) ≤ (n : Int)) :
    ∀ q, 0 ≤ q → q < t → ¬r.Team (club t d q) (start n) 0 := by
  apply team_bound r (by omega) tt n
  unfold teamBound
  split
  · next e =>
    rw [if_pos (by omega)] at units
    have h : d=2 := by omega
    rw [h,show 2*r.base*((2+2)*r.base+2)=4*r.base*(2*r.base+1) by grind]
    exact units
  · rwa [if_neg (by omega)] at units

end Longest.Rules
