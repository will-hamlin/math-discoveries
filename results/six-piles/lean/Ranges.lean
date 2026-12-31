import Formula

/-! Information retained by a smaller row. Each pair (u,v) denotes u-v
as an integer, even though the tests use only natural numbers. -/
namespace Six

def sameQ (u v U V : Nat) : Prop :=
  u+V = U+v ∨ (u ≤ v ∧ U ≤ V) ∨
  (v+7 ≤ u ∧ V+7 ≤ U ∧ (u+V)%6 = (U+v)%6)

def sameX (u v U V : Nat) : Prop :=
  u+V = U+v ∨ (u+3 ≤ v ∧ U+3 ≤ V) ∨
  (v+4 ≤ u ∧ V+4 ≤ U ∧ (u+V)%4 = (U+v)%4)

def sameZ (u v U V : Nat) : Prop :=
  u+V = U+v ∨ (u+4 ≤ v ∧ U+4 ≤ V) ∨ (v+3 ≤ u ∧ V+3 ≤ U)

structure Same (a b c d h A B C D H : Nat) : Prop where
  pa : a%2 = A%2
  pb : b%2 = B%2
  pc : c%2 = C%2
  ph : h%2 = H%2
  ga : min a 1 = min A 1
  gb : min b 1 = min B 1
  gc : min c 1 = min C 1
  gd : min d 1 = min D 1
  gh : min h 2 = min H 2
  res : rem3 a b d h = rem3 A B D H
  sq : sameQ (2*a+b) d (2*A+B) D
  sx : sameX b (a+d) B (A+D)
  sz : sameZ b (a+d+2*h) B (A+D+2*H)

set_option maxHeartbeats 900000

/-- After any allowed move, Q decreases by 0, 1, 2 or 3.
The second subtraction p is either zero or three. -/
theorem qtest {u v U V s t S T p : Nat}
    (eq : sameQ u v U V) (low : s+v ≤ u+t) (high : u+t ≤ s+v+3)
    (change : u+t+S+V = U+T+s+v) (small : p ≤ 3) :
    (s-t-p)%2 = (S-T-p)%2 ∧ (s-t-p)%6 = (S-T-p)%6 := by
  rcases eq with e | e | e
  · constructor <;> omega
  · constructor <;> omega
  · constructor <;> omega

theorem xtest {u v U V s t S T : Nat}
    (eq : sameX u v U V) (low : s+v ≤ u+t+3) (high : u+t ≤ s+v+3)
    (change : u+t+S+V = U+T+s+v) :
    (s-t = 0 ↔ S-T = 0) ∧ (s-t)%4 = (S-T)%4 := by
  rcases eq with e | e | e <;> constructor <;> omega

theorem ztest {u v U V s t S T : Nat}
    (eq : sameZ u v U V) (low : s+v ≤ u+t+3) (high : u+t ≤ s+v+3)
    (change : u+t+S+V = U+T+s+v) : t ≤ s ↔ T ≤ S := by
  rcases eq with e | e | e <;> omega

end Six
