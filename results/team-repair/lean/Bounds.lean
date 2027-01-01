import Growth

namespace Longest.Rules
open Move
variable {r : Rules} {owns : Int → Prop} {s u v t q d h j m : Int} {a b : Board}

theorem long_run (pd : 0 < d) (tt : r.base+2 ≤ t)
    (l : 0 ≤ q) (lo : q < t) :
    ∃ s, 0 ≤ s ∧ s ≤ d*r.base+d ∧ Gap (club t d q) s (d*r.base+d) := by
  have h := r.rates
  have e : (r.base+1)*d=d*r.base+d := by rw [Int.add_mul,Int.one_mul,Int.mul_comm]
  by_cases a : r.base+1 ≤ q
  · have v := Int.mul_le_mul_of_nonneg_right a (show 0 ≤ d by omega)
    refine ⟨0,by decide,?_,(prior pd lo).subset (Int.le_refl _) (by omega)⟩
    have z := Int.mul_nonneg (by omega : 0 ≤ r.base+1) (show 0 ≤ d by omega)
    omega
  · have u := Int.mul_le_mul_of_nonneg_right (show q+1 ≤ r.base+1 by omega)
      (show 0 ≤ d by omega)
    have v := Int.mul_le_mul_of_nonneg_right (show r.base+1 ≤ t-1 by omega)
      (show 0 ≤ d by omega)
    refine ⟨(q+1)*d,Int.mul_nonneg (by omega) (by omega),by omega,?_⟩
    exact (following pd (by omega) l lo).subset (Int.le_refl _) (by omega)

theorem reach_gap (u : r.Team owns a 0) (x : Good a)
    (l : 0 ≤ s) (h : s ≤ m) (v : 0 ≤ j) (units : (m+j)*r.base ≤ a 0) :
    ∃ w, r.Team owns w s ∧ Good w ∧ j*r.base ≤ w 0 := by
  have h₁ := r.rates
  have w := Int.mul_le_mul_of_nonneg_right h (show 0 ≤ r.base by omega)
  have z := Int.mul_nonneg v (show 0 ≤ r.base by omega)
  rw [Int.add_mul] at units
  obtain ⟨w₁,t₁,x₁,m₁,_⟩ := follow_int l u x (by omega)
  rw [Int.zero_add] at t₁
  exact ⟨w₁,t₁,x₁,by omega⟩

theorem sufficient_many (pd : 0 < d) (tt : r.base+2 ≤ t) (l : 0 ≤ q) (lo : q < t)
    (u : r.Team (club t d q) a 0) (x : Good a)
    (units : ((d*r.base+d)+d*r.base)*r.base ≤ a 0) : False := by
  have h := r.rates
  obtain ⟨s,n,v,g⟩ := long_run pd tt l lo
  have j := Int.mul_le_mul_of_nonneg_left (show 1 ≤ r.base by omega)
    (show 0 ≤ d by omega)
  rw [Int.mul_one] at j
  obtain ⟨w,t₁,x₁,m⟩ := reach_gap u x n v (by omega) units
  exact shortcut (club_apart pd (by omega)) pd j g t₁ x₁ m (by have := x₁ 1;omega)

theorem sufficient_few (pd : 0 < d) (tt : t = r.base+1) (l : 0 ≤ q) (lo : q < t)
    (u : r.Team (club t d q) a 0) (x : Good a)
    (units : ((d*r.base+d)+(d*(d*r.base+d)+d*r.c))*r.base ≤ a 0) : False := by
  have h := r.rates
  have j := Int.mul_nonneg (show 0 ≤ d by omega) (show 0 ≤ r.base by omega)
  have f := Int.mul_nonneg (show 0 ≤ d by omega) (show 0 ≤ d*r.base+d by omega)
  have m := Int.mul_nonneg (show 0 ≤ d by omega) (show 0 ≤ r.c by omega)
  have g := following pd (by omega) l lo
  have eq : (t-1)*d=d*r.base := by rw [tt,Int.add_sub_cancel,Int.mul_comm]
  rw [eq] at g
  have b := Int.mul_le_mul_of_nonneg_right (show q+1 ≤ t by omega)
    (show 0 ≤ d by omega)
  have e : t*d=d*r.base+d := by rw [tt,Int.add_mul,Int.one_mul,Int.mul_comm]
  obtain ⟨w,t₁,x₁,m₁⟩ := reach_gap u x (s := (q+1)*d)
    (Int.mul_nonneg (by omega) (by omega)) (by omega) (by omega) units
  apply small_team_count pd tt d.toNat g t₁ x₁
  · have := x₁ 1;omega
  · rwa [show (d.toNat : Int)=d by omega]

end Longest.Rules
