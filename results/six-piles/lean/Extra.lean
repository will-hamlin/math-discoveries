import Classification
import Inputs

namespace Six

set_option maxHeartbeats 1200000

theorem bridge (a b c d h : Nat) (r : rem3 a b d h = 1) :
    rule a b c d h = rule a b c d (h+2) := by
  let q := 2*a+b-d
  let p := if a%2 == 1 && b%2 == 0 then 3 else 0
  let x := b-(a+d)
  have branch :
      ((q-p)%2 == 1 &&
        (if h == 0 || decide (a+d+2*h ≤ b) then h%2 == 0
         else if x == 0 then (q-p)%6 == 1 else x%4 == 1)) =
      ((q-p)%2 == 1 &&
        (if h+2 == 0 || decide (a+d+2*(h+2) ≤ b) then (h+2)%2 == 0
         else if x == 0 then (q-p)%6 == 1 else x%4 == 1)) := by
    have pp : p=0 ∨ p=3 := by unfold p; split <;> simp
    unfold rem3 at r
    unfold q x
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
    split <;> split <;> (try split) <;> simp only [beq_iff_eq] <;> omega
  unfold rule
  dsimp only
  rw [branch]

theorem extra_works {y : Board} (h : extraCone y) : onInputs 1 y := by
  rcases h with ⟨r,v,w,rfl⟩
  intro x sx tx
  have so : sorted (add x ⟨r,r,r+2*v,r+2*v+2*w,r+4*v+2*w,r+4*v+2*w+2⟩) := by
    simp only [sorted,add] at *
    omega
  have rs : total (add x ⟨r,r,r+2*v,r+2*v+2*w,r+4*v+2*w,r+4*v+2*w+2⟩) % 3 ≠ 2 := by
    simp only [total,add] at *
    omega
  rw [winner _ sx (by omega),winner _ so rs]
  have eq : forecast (add x ⟨r,r,r+2*v,r+2*v+2*w,r+4*v+2*w,r+4*v+2*w+2⟩) = forecast x := by
    unfold forecast
    unfold sorted at sx
    have cls : rem3 (x.a-x.w) (x.b-x.a) (x.d-x.c) (x.e-x.d) = 1 := by
      unfold rem3
      unfold total at tx
      omega
    rw [bridge _ _ (x.c-x.b) _ _ cls,
      ← invariant (x.a-x.w) (x.b-x.a) (x.c-x.b) (x.d-x.c) (x.e-x.d+2) v w]
    simp only [add]
    congr 1 <;> omega
  rw [eq]

end Six
