import Apart

namespace Longest.Rules
open Move
variable {r : Rules} {owns : Int → Prop} {s u v t q d h j m : Int} {a b : Board}

theorem club_apart (pd : 0 < d) (tt : 2 ≤ t) : Apart (club t d q) d := by
  intro i hi hj
  unfold club at hi hj
  have e : (i+d)/d = i/d+1 := by
    simpa using Int.add_mul_ediv_right i 1 (show d ≠ 0 by omega)
  rw [e,Int.add_emod,hi,Int.emod_eq_of_lt (show (0 : Int) ≤ 1 by decide) (show 1 < t by omega)] at hj
  have v := Int.emod_nonneg (i/d) (show t ≠ 0 by omega)
  have w := Int.emod_lt_of_pos (i/d) (show 0 < t by omega)
  exact separate (by omega) (by omega) (by omega) (by omega) (by omega) hj

theorem following (pd : 0 < d) (tt : 2 ≤ t) (n : 0 ≤ q) (lo : q < t) :
    Gap (club t d q) ((q+1)*d) ((t-1)*d) := by
  intro i a b hi
  have l := (Int.le_ediv_iff_mul_le pd).mpr a
  have e : (q+1)*d+(t-1)*d = (q+t)*d := by grind
  rw [e] at b
  have k := (Int.ediv_lt_iff_lt_mul pd).mpr b
  unfold club at hi
  exact separate (by omega) lo n (by omega) k hi

theorem prior (pd : 0 < d) (lo : q < t) : Gap (club t d q) 0 (q*d) := by
  intro i a b hi
  rw [Int.zero_add] at b
  have l := Int.ediv_nonneg a (by omega : 0 ≤ d)
  have k := (Int.ediv_lt_iff_lt_mul pd).mpr b
  unfold club at hi
  rw [Int.emod_eq_of_lt l (by omega)] at hi
  omega

theorem another (pd : 0 < d) (g : Gap (club t d q) s h) :
    Gap (club t d q) (s+t*d) h := by
  intro i a b hi
  apply g (i-t*d) (by omega) (by omega)
  have e : club t d q ((i-t*d)+t*d) := by rw [Int.sub_add_cancel];exact hi
  unfold club at *
  rw [Int.add_mul_ediv_right _ _ (by omega),
      show (i-t*d)/d+t=(i-t*d)/d+1*t by omega,Int.add_mul_emod_self_right] at e
  exact e

end Longest.Rules
