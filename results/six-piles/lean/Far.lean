import Inputs
import Probes

namespace Six

def high (x : Board) : Prop := x.w + x.a + x.b + x.c + x.d ≤ x.e
def pour (x : Board) (k : Nat) : Board := {x with e := x.e+k}

set_option maxHeartbeats 1000000

theorem higher (x : Board) (k : Nat) (top : high x) :
    losing x ↔ losing (pour x k) := by
  induction eq : total x using Nat.strongRecOn generalizing x with
  | ind n ih =>
    rw [losing.eq_def x, losing.eq_def (pour x k)]
    constructor
    · intro l y t p
      let z : Board := {y with e := y.e-k}
      have enough : y.e ≥ k := by
        simp only [step,pour,total,high,unitDrop] at top t
        omega
      have u : step x z := by
        simp only [step,pour,total,high,unitDrop,sorted,z] at top t ⊢
        omega
      have hz : high z := by
        simp only [step,total,high,unitDrop] at top u ⊢
        omega
      have drop : total z < n := by unfold step at u; omega
      have same : pour z k = y := by
        simp [z,pour,Nat.sub_add_cancel enough]
      exact l z u ((ih _ drop z hz rfl).mpr (same.symm ▸ p))
    · intro l y t p
      have u : step (pour x k) (pour y k) := by
        simp only [step,pour,total,high,unitDrop,sorted] at top t ⊢
        omega
      have hy : high y := by
        simp only [step,total,high,unitDrop] at top t ⊢
        omega
      have drop : total y < n := by unfold step at t; omega
      exact l _ u ((ih _ drop y hy rfl).mp p)

def far (a b c d : Nat) : Bool := rule a b c d (b+1)

theorem far_eq {a b c d h : Nat} (big : b < h) : rule a b c d h = far a b c d := by
  have r : ¬a+d+2*h ≤ b := by omega
  have s : ¬a+d+2*(b+1) ≤ b := by omega
  have ne : h ≠ 0 := by omega
  simp [far,rule,r,s,ne]

theorem sound_far {a b c d h : Nat} (big : 4*a+3*b+2*c+d < h) :
    losing (board a b c d h) ↔ far a b c d = true := by
  have top : high (board a b c d h) := by
    simp only [board,high]
    omega
  by_cases r : rem3 a b d h = 2
  · have eq : pour (board a b c d h) 1 = board a b c d (h+1) := by
      simp only [pour,board,Board.mk.injEq]
      repeat' first | constructor | rfl | omega
    rw [higher _ 1 top,eq,formula _ _ _ _ _ (by unfold rem3 at *; omega),
        far_eq (by omega)]
  rw [formula _ _ _ _ _ r,far_eq (by omega)]

def LongStable (u v w s : Nat) : Prop :=
  ∀ a b c d, far a b c d = far (a+u) (b+v) (c+w) (d+s)

theorem action {j : Nat} {y : Board} (sy : sorted y) (p : onInputs j y)
    {a b c d h : Nat} (r : rem3 a b d h = j) :
    losing (board a b c d h) ↔
    losing (board (a+(y.a-y.w)) (b+(y.b-y.a)) (c+(y.c-y.b)) (d+(y.d-y.c)) (h+(y.e-y.d))) := by
  have sx : sorted (board a b c d h) := by simp only [board,sorted]; omega
  have v := p _ sx ((residue _ _ _ _ _).trans r)
  have e : add (board a b c d h) y = raised y.w
      (board (a+(y.a-y.w)) (b+(y.b-y.a)) (c+(y.c-y.b)) (d+(y.d-y.c)) (h+(y.e-y.d))) := by
    simp only [board,raised,add,sorted,Board.mk.injEq] at *
    omega
  rw [e,raise_all] at v
  exact v

theorem remote {j : Nat} {y : Board} (sj : j ≤ 2) (sy : sorted y) (p : onInputs j y) :
    LongStable (y.a-y.w) (y.b-y.a) (y.c-y.b) (y.d-y.c) := by
  intro a b c d
  let n := 4*(a+y.a)+3*(b+y.b)+2*(c+y.c)+d+y.d+1
  let h := 3*n + (a+2*b+d+j)%3
  have r : rem3 a b d h = j := by unfold rem3 h; omega
  have v := action sy p (a:=a) (b:=b) (c:=c) (d:=d) (h:=h) r
  rw [sound_far (by unfold h n; omega),sound_far (by unfold h n; omega)] at v
  exact Bool.eq_iff_iff.mpr v

theorem constraints {u v w s : Nat} (p : LongStable u v w s) :
    u=0 ∧ v%2=0 ∧ w%2=0 ∧ v=s := by
  have times (n : Nat) : LongStable (n*u) (n*v) (n*w) (n*s) := by
    induction n with
    | zero => simp [LongStable]
    | succ n ih =>
      intro a b c d
      rw [p,ih (a+u) (b+v) (c+w) (d+s)]
      simp only [Nat.succ_mul]
      congr 1 <;> omega
  have parity := p 0 0 0 (2*u+v)
  unfold far at parity
  rw [clear_line (by omega),clear_line (by omega)] at parity
  simp at parity
  have q := times 12
  have sl : 2*u+v = s := by
    by_cases up : s < 2*u+v
    · have e := q (4*v+2) 0 0 (8*v+9)
      unfold far at e
      rw [clear_line (by omega),below (by omega) (by omega) (by omega)] at e
      have one : (2*(4*v+2+12*u)+12*v-(8*v+9+12*s))%6=1 := by omega
      simp [one,show (12*w)%2=0 by omega,show (4*v+2)%2=0 by omega] at e
    by_cases down : 2*u+v < s
    · have e := q 2 0 0 3
      unfold far at e
      rw [below (by decide) (by decide) (by decide),clear_line (by omega)] at e
      simp [show (2+12*u)%2=0 by omega,show (12*v)%2=0 by omega,
        show (12*w)%2=0 by omega] at e
    omega
  by_cases start : u=0
  · omega
  have e := q 0 5 1 0
  unfold far at e
  rw [beyond (by decide) (by decide) (by decide) (by decide) (by decide),
      below (by omega) (by omega) (by omega)] at e
  have xx : (2*(12*u)+(5+12*v)-(12*s))%6=5 := by omega
  simp [xx,show (1+12*w)%2=1 by omega] at e

end Six
