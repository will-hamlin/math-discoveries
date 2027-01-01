import Repeats

namespace Longest.Rules
open Move
variable {r : Rules} {owns : Int → Prop} {s u v t q d h j m : Int} {a b : Board}

theorem eat_units (r : Rules) (a : Board) (m : Int) :
    r.repeatMove a (split 0) m 0 = a 0 - m*r.base := by
  have := r.hk
  simp [repeatMove,change,give,need,base,show r.k≠0 by omega]
  grind

theorem gain_ones (r : Rules) (a : Board) (m : Int) :
    r.repeatMove a (split 0) m 1 = a 1 + m := by
  have := r.hk
  simp [repeatMove,change,give,need,show r.k≠0 by omega]

theorem exchange (r : Rules) (a : Board) (m d : Int) :
    r.repeatMove (r.repeatMove a (split 0) m) (combine 1) d =
      r.repeatMove (r.repeatMove a (split 0) (m+d)) (split 1) d := by
  funext i
  have e : r.change (split 1) i = r.change (combine 1) i - r.change (split 0) i := by
    exact r.difference 1 i
  simp only [repeatMove,e,Int.add_mul,Int.mul_sub]
  omega

theorem shorter (dn : 0 < d) (mn : d ≤ m)
    (gap : Gap owns s m) (u : r.Team owns a s) (x : Good a)
    (units : m*r.base ≤ a 0) (ready : d*r.base ≤ a 1+m) :
    r.Team owns (r.repeatMove (r.repeatMove a (split 0) m) (split 1) d) (s+m) := by
  have h := r.rates
  have e := Int.mul_nonneg (show 0 ≤ d by omega) (show 0 ≤ r.base by omega)
  have eq : (m-d)*r.base = m*r.base-d*r.base := Int.sub_mul _ _ _
  obtain ⟨v,w⟩ := fold_split (i := 0) (m := m-d) (by omega)
    (gap.subset (Int.le_refl _) (by omega)) u x (by omega)
  have eq₂ : d*r.base=d*r.c+d := by rw [base,Int.mul_add,Int.mul_one]
  obtain ⟨l,_⟩ := fold_first (m := d) (by omega)
    (gap.subset (by omega) (by omega)) v w
    (by rw [eat_units];omega) (by rw [gain_ones];omega)
  rw [exchange, Int.sub_add_cancel,show s+(m-d)+d=s+m by omega] at l
  exact l

theorem shortcut (ap : Apart owns d) (dn : 0 < d) (mn : d ≤ m)
    (gap : Gap owns s (m+d)) (u : r.Team owns a s) (x : Good a)
    (units : m*r.base ≤ a 0) (ready : d*r.base ≤ a 1+m) : False := by
  have v := shorter dn mn (gap.subset (Int.le_refl _) (by omega)) u x units ready
  obtain ⟨w,z⟩ := fold_split (i := 0) (m := m) (by omega)
    (gap.subset (Int.le_refl _) (by omega)) u x units
  have t := fold_split (i := 1) (m := d) (by omega)
    (gap.subset (by omega) (by omega)) w z (by rw [gain_ones];omega)
  exact disjoint_plays ap v t.1

end Longest.Rules
