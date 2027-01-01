import Std

/-! Independent digit weights. This encoding allows indicators, generating
functions, and restrictions on whole intervals of positions. -/
namespace DigitLaw

def a : Nat → Nat
  | 0 => 1
  | 1 => 1
  | n+2 => (n+1)*a (n+1) + a n

theorem a_pos (i : Nat) : 1 ≤ a i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    match i with
    | 0 | 1 => decide
    | i+2 => rw [a]; have := ih i (by omega); omega

theorem a_grows (i : Nat) : a i ≤ a (i+1) := by
  cases i with
  | zero => decide
  | succ i =>
    rw [a.eq_3 i, Nat.succ_mul]
    omega

def sum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => sum f n + f n

theorem sum_ext {f g : Nat → Int} {n : Nat} (h : ∀ i, i < n → f i = g i) :
    sum f n = sum g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sum, sum, ih (fun i hi => h i (by omega)), h _ (by omega)]

theorem sum_add (f : Nat → Int) (m n : Nat) :
    sum f (m+n) = sum f m + sum (fun k => f (m+k)) n := by
  induction n with
  | zero => simp [sum]
  | succ n ih =>
    rw [Nat.add_succ, sum, ih, sum.eq_2 (fun k => f (m+k))]
    omega

theorem sum_scale (f : Nat → Int) (m : Nat) (c : Int) :
    sum (fun k => c*f k) m = c * sum f m := by
  induction m with
  | zero => simp [sum]
  | succ n ih => rw [sum, ih, sum, Int.mul_add]

theorem sum_one (m : Nat) : sum (fun _ => 1) m = m := by
  induction m with
  | zero => simp [sum]
  | succ m ih => simp [sum,ih]

abbrev Weights := Nat → Nat → Int

def score (w : Weights) : Nat → Nat → Int
  | 0, _ => 1
  | n+1, x => w (n+1) (x / a (n+1)) * score w n (x % a (n+1))

def full (w : Weights) (n : Nat) := sum (score w n) (a (n+1))
def top (w : Weights) (n : Nat) := sum (fun t => score w n (a n+t)) (a (n+1)-a n)

theorem quotient (w : Weights) (n i t : Nat) (h : t < a (n+1)) :
    score w (n+1) (i*a (n+1)+t) = w (n+1) i * score w n t := by
  rw [score]
  have z := a_pos (n+1)
  rw [Nat.add_comm (i*a (n+1)) t, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt h,
    Nat.zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h]

theorem block (w : Weights) (n i : Nat) :
    sum (score w (n+1)) (i*a (n+1)) = sum (w (n+1)) i * full w n := by
  induction i with
  | zero => simp [sum]
  | succ i ih =>
    rw [Nat.succ_mul, sum_add, ih, sum.eq_2 (w (n+1)), Int.add_mul]
    congr 1
    unfold full
    rw [← sum_scale]
    exact sum_ext (quotient w n i)

end DigitLaw
