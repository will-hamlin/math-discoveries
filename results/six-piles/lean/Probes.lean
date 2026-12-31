import Answer
import Question

/-! Necessity of the four linear and parity restrictions on an addition.
A translation of the five gaps is (u,v,w,s,t). -/
namespace Six
set_option maxHeartbeats 1100000

def Stable (j u v w s t : Nat) : Prop :=
  ∀ a b c d h : Nat, rem3 a b d h = j →
    rule a b c d h = rule (a+u) (b+v) (c+w) (d+s) (h+t)

variable {j u v w s t a b c d h : Nat}

theorem gap_action (small : j ≤ 1) (y : Board) (sortedY : sorted y)
    (hy : preserves j y) :
    Stable j (y.a-y.w) (y.b-y.a) (y.c-y.b) (y.d-y.c) (y.e-y.d) := by
  intro a b c d h hj
  have so : sorted (board a b c d h) := by simp only [board,sorted]; omega
  have r : total (board a b c d h) % 3 = j := (residue a b c d h).trans hj
  have ts : sorted (add (board a b c d h) y) := by
    simp only [add,sorted] at *
    omega
  have tr : total (add (board a b c d h) y) % 3 ≠ 2 := by
    have ty := hy.1
    simp only [add,total] at *
    omega
  have act := hy.2 _ so r
  rw [formula _ _ _ _ _ (by omega), winner _ ts tr] at act
  have e : forecast (add (board a b c d h) y) =
      rule (a+(y.a-y.w)) (b+(y.b-y.a)) (c+(y.c-y.b)) (d+(y.d-y.c)) (h+(y.e-y.d)) := by
    simp only [forecast,board,add]
    unfold sorted at sortedY
    congr 1 <;> omega
  rw [e] at act
  exact Bool.eq_iff_iff.mpr act

theorem iterate (p : Stable j u v w s t) (r : rem3 u v s t = 0) (n : Nat) :
    Stable j (n*u) (n*v) (n*w) (n*s) (n*t) := by
  induction n with
  | zero => simp [Stable]
  | succ n ih =>
    intro a b c d h hr
    rw [p _ _ _ _ _ hr, ih (a+u) (b+v) (c+w) (d+s) (h+t) (by unfold rem3 at *; omega)]
    simp only [Nat.succ_mul]
    congr 1 <;> omega

theorem clear_line (l : 2*a+b ≤ d) :
    rule a b c d h = (a%2 == 0 && b%2 == 0 && c%2 == 0) := by
  simp [rule, Nat.sub_eq_zero_of_le l]

theorem even_front (p : Stable j u v w s t) (r : j ≤ 1) :
    u%2 = 0 ∧ v%2 = 0 ∧ w%2 = 0 := by
  have e := p 0 0 0 (6*u+3*v) j (by unfold rem3; omega)
  rw [clear_line (by omega),clear_line (by omega)] at e
  simp at e
  omega

theorem below (pa : a%2=0) (ph : 0<h) (x : b ≤ a+d) :
    rule a b c d h =
      if (2*a+b-d)%6 = 1 then c%2 == 1 else b%2 == 0 && c%2 == 0 := by
  have y : ¬ a+d+2*h ≤ b := by omega
  have ce : (a+c)%2 = c%2 := by omega
  have hn : h ≠ 0 := by omega
  have xx := Nat.sub_eq_zero_of_le x
  by_cases q : (2*a+b-d)%6 = 1
  · have odd : (2*a+b-d)%2 = 1 := by omega
    simp [rule,pa,hn,y,ce,xx,q,odd]
  · simp [rule,pa,hn,y,xx,q]

theorem beyond (pa : a%2=0) (pc : c%2=1) (ph : 0<h)
    (z : b < a+d+2*h) (x : (b-(a+d))%4 = 1) : rule a b c d h = true := by
  have xx : b-(a+d) ≠ 0 := by omega
  have ce : (a+c)%2 = 1 := by omega
  have q : (2*a+b-d)%2 = 1 := by omega
  have hn : h ≠ 0 := by omega
  simp [rule,pa,ce,xx,x,hn,Nat.not_le.mpr z,q]

theorem slope (p : Stable j (12*u) (12*v) (12*w) (12*s) (12*t)) (r : j ≤ 1) :
    2*u+v = s := by
  by_cases up : s < 2*u+v
  · have e := p (4*v+2) 0 0 (8*v+9) (2+j) (by unfold rem3; omega)
    rw [clear_line (by omega),below (by omega) (by omega) (by omega)] at e
    have one : (2*(4*v+2+12*u)+(12*v)-(8*v+9+12*s))%6=1 := by omega
    have zero : (12*w)%2=0 := by omega
    simp [one,zero,show (4*v+2)%2=0 by omega] at e
  by_cases down : 2*u+v < s
  · have e := p 2 0 0 3 (2+j) (by unfold rem3; omega)
    rw [below (by decide) (by omega) (by decide),clear_line (by omega)] at e
    have ha : (2+12*u)%2=0 := by omega
    have hb : (12*v)%2=0 := by omega
    have hc : (12*w)%2=0 := by omega
    simp [ha,hb,hc] at e
  omega

theorem ends (p : Stable j (12*u) (12*v) (12*w) (12*s) (12*t))
    (r : j ≤ 1) (sl : 2*u+v=s) : u=0 ∧ t=0 := by
  have start : u=0 := by
    apply Classical.byContradiction
    intro ne
    have e := p 0 5 1 0 (4+j) (by unfold rem3; omega)
    rw [beyond (by decide) (by decide) (by omega) (by omega) (by decide),
        below (by omega) (by omega) (by omega)] at e
    have xx : (2*(12*u)+(5+12*v)-(12*s))%6=5 := by omega
    have co : (1+12*w)%2=1 := by omega
    simp [xx,co] at e
  refine ⟨start,?_⟩
  apply Classical.byContradiction
  intro ne
  have e := p 0 (5+4*j) 1 0 1 (by unfold rem3; omega)
  have init : rule 0 (5+4*j) 1 0 1 = false := by
    rcases show j=0 ∨ j=1 by omega with rfl|rfl <;> decide +kernel
  rw [init,beyond (by omega) (by omega) (by omega) (by omega) (by omega)] at e
  contradiction

theorem classification (small : j ≤ 1) (p : Stable j u v w s t)
    (r : rem3 u v s t = 0) :
    u=0 ∧ v%2=0 ∧ w%2=0 ∧ s=v ∧ t=0 := by
  have p₁ := iterate p r 12
  have sl := slope p₁ small
  have e := ends p₁ small sl
  have parity := even_front p small
  omega

end Six
