import Follow

namespace Longest.Rules
open Move
variable {r : Rules} {owns : Int → Prop} {s u v t q d h j m : Int} {a b : Board}

/-- Spending d consecutive turns after the opposition's db unit moves
must increase the second box. Otherwise the shorter play is available. -/
theorem growth (ap : Apart owns d) (dn : 0 < d)
    (gap : Gap owns s (d*r.base)) (u : r.Team owns a s) (x : Good a)
    (units : (d*r.base+d)*r.base ≤ a 0) :
    ∃ w, r.Team owns w (s+(d*r.base+d)) ∧ Good w ∧
      a 0-(d*r.base+d)*r.base ≤ w 0 ∧ a 1 < w 1 := by
  have h := r.rates
  have z := Int.mul_le_mul_of_nonneg_left (show 1 ≤ r.base by omega)
    (show 0 ≤ d by omega)
  rw [Int.mul_one] at z
  rw [Int.add_mul] at units
  have y := x 1
  have v := shorter dn z gap u x (by omega) (by omega)
  obtain ⟨w,f⟩ := fold_split (i := 0) (by omega) gap u x (by omega)
  obtain ⟨j,t,l,p,q,eq⟩ := follow_int (m := d) (by omega) w f (by rw [eat_units];omega)
  rw [eat_units] at p
  rw [gain_ones] at q eq
  rw [Int.add_mul,← Int.add_assoc]
  refine ⟨j,t,l,by omega,?_⟩
  by_cases e : a 1 < j 1
  · exact e
  rw [eq (by omega)] at t
  exact False.elim (disjoint_plays ap v t)

theorem small_team_count (dn : 0 < d) (tt : t = r.base+1) (n : Nat)
    (gap : Gap (club t d q) s (d*r.base)) (u : r.Team (club t d q) a s) (x : Good a)
    (high : d ≤ a 1+n)
    (units : ((n : Int)*(d*r.base+d)+d*r.c)*r.base ≤ a 0) : False := by
  have h := r.rates
  have ap := club_apart (q := q) dn (show 2 ≤ t by omega)
  have dc := Int.mul_le_mul_of_nonneg_left r.hc (show 0 ≤ d by omega)
  rw [Int.mul_one] at dc
  have dcb : d*r.base=d*r.c+d := by rw [base,Int.mul_add,Int.mul_one]
  induction n generalizing a s with
  | zero =>
    rw [Int.natCast_zero,Int.zero_mul,Int.zero_add] at units
    apply shortcut (m := d*r.c) ap dn dc _ u x units (by omega)
    rwa [← dcb]
  | succ n ih =>
    let w := d*r.base+d
    have l : 0 ≤ w := by unfold w;omega
    have nz := Int.mul_nonneg (show (0 : Int) ≤ n by omega) l
    have v := Int.mul_nonneg (show 0 ≤ (n : Int)*w+d*r.c by omega)
      (show 0 ≤ r.base by omega)
    have eq : (((n.succ : Nat) : Int)*w+d*r.c)*r.base =
        ((n : Int)*w+d*r.c)*r.base + w*r.base := by
      rw [Int.natCast_succ, Int.add_mul _ 1 w, Int.one_mul, Int.add_right_comm, Int.add_mul]
    change (((n.succ : Nat) : Int)*w+d*r.c)*r.base ≤ a 0 at units
    rw [eq] at units
    obtain ⟨j,t₁,x₁,m,y⟩ := growth ap dn gap u x (by change w*r.base ≤ a 0;omega)
    have eq₂ : t*d = d*r.base+d := by rw [tt,Int.add_mul,Int.one_mul,Int.mul_comm r.base]
    have g := another dn gap
    rw [eq₂] at g
    exact ih g t₁ x₁ (by omega) (by
      change a 0-w*r.base ≤ j 0 at m
      change ((n : Int)*w+d*r.c)*r.base ≤ j 0
      omega)

end Longest.Rules
