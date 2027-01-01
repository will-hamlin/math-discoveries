import Std


/-! Nonconstant recurrence game. Boxes use the source's indices starting at 1.
The unused box 0 is zero in every reachable state. -/
namespace NoSplit

abbrev Board := Nat → Int

def denomination : Nat → Int
  | 0 => 1
  | 1 => 1
  | j+2 => (↑j+1) * denomination (j+1) + denomination j

def start (n : Int) : Board := fun u => if u = 1 then n else 0

def prev (i : Nat) := max 1 (i-1)

def Active (x : Board) (i : Nat) :=
  1 ≤ i ∧ (if i = 1 then 2 ≤ x 1 else (i : Int) ≤ x i ∧ 1 ≤ x (i-1))

def Split (x : Board) (i : Nat) := 2 ≤ i ∧ (i : Int) < x i

def single (i : Nat) (c : Int) : Board := fun u => if u = i then c else 0

def change (i : Nat) : Board :=
  fun u => single (i+1) 1 u - single i i u - single (prev i) 1 u

def step (x : Board) (i : Nat) : Board := fun u => x u + change i u

def Good (x : Board) := ∀ u, 0 ≤ x u

def dot (f x : Board) : Nat → Int
  | 0 => 0
  | n+1 => dot f x n + x n * f n

def Represents (x : Board) (n : Int) := ∃ k, ∀ u, k ≤ u → dot denomination x u = n

def weight (i : Nat) : Int := if 2 ≤ i then 1 else 0

def below (x : Board) (j : Nat) := dot weight x j

theorem dot_add (f x y : Board) (n : Nat) :
    dot f (fun u => x u + y u) n = dot f x n + dot f y n := by
  induction n with
  | zero => simp [dot]
  | succ n ih => simp only [dot, ih, Int.add_mul]; omega

theorem dot_sub (f x y : Board) (n : Nat) :
    dot f (fun u => x u - y u) n = dot f x n - dot f y n := by
  induction n with
  | zero => simp [dot]
  | succ n ih => simp only [dot, ih, Int.sub_mul]; omega

theorem dot_single (f : Board) (i n : Nat) (b : Int) :
    dot f (single i b) n = if i < n then b * f i else 0 := by
  induction n with
  | zero => simp [dot]
  | succ n ih =>
    rw [dot, ih]
    unfold single
    grind

theorem dot_step (f x : Board) (i n : Nat) :
    dot f (step x i) n = dot f x n + (if i+1 < n then f (i+1) else 0) -
    (if i < n then (i : Int)*f i else 0) - (if prev i < n then f (prev i) else 0) := by
  unfold step change
  rw [dot_add, dot_sub, dot_sub, dot_single, dot_single, dot_single, Int.one_mul, Int.one_mul]
  omega

variable {x : Board} {i j u n : Nat} {t : Int}

theorem Active.high (a : Active x i) (h : 2 ≤ i) :
    (i : Int) ≤ x i ∧ 1 ≤ x (i-1) := by
  have := a.2
  rwa [if_neg (show i ≠ 1 by omega)] at this

theorem step_good (g : Good x) (a : Active x i) : Good (step x i) := by
  intro u
  have pos := a.1
  have := g u
  by_cases root : i = 1
  · subst i
    have low : 2 ≤ x 1 := a.2
    simp only [step, change, single, prev]
    grind
  have hi := a.high (by omega)
  have e : prev i = i-1 := Nat.max_eq_right (by omega)
  simp only [step, change, single, e]
  grind

theorem rec_price (i : Nat) (hi : 1 ≤ i) :
    denomination (i+1) = (i : Int)*denomination i + denomination (prev i) := by
  cases i with
  | zero => omega
  | succ i =>
    rw [denomination]
    cases i with
    | zero => rfl
    | succ i =>
      have p : prev (i+1+1) = i+1 := Nat.max_eq_right (by omega)
      simp only [p, Int.natCast_succ]

theorem start_rep (t : Int) : Represents (start t) t := by
  refine ⟨2, fun n h => ?_⟩
  change dot denomination (single 1 t) n = t
  rw [dot_single, if_pos (by omega)]
  simp [denomination]

theorem Represents.step_rep (z : Represents x t) (a : Active x i) :
    Represents (step x i) t := by
  obtain ⟨k,h⟩ := z
  refine ⟨k+i+2, fun n b => ?_⟩
  have := a.1
  have small : prev i < n := by unfold prev; omega
  rw [dot_step, h _ (by omega), if_pos (by omega), if_pos (by omega), if_pos small,
    rec_price i a.1]
  omega

theorem positive (j : Nat) : 1 ≤ denomination j := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    match j with
    | 0 | 1 => exact Int.le_refl _
    | i+2 =>
      rw [denomination]
      have := ih i (by omega)
      have := ih (i+1) (by omega)
      have := Int.mul_nonneg (show (0 : Int) ≤ (i : Int)+1 by omega)
        (show 0 ≤ denomination (i+1) by omega)
      omega

theorem inc (j : Nat) (h : 1 ≤ j) : denomination j < denomination (j+1) := by
  have t := positive (prev j)
  have p := positive j
  have a := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ (j : Int) by omega)
    (show 0 ≤ denomination j by omega)
  rw [Int.one_mul] at a
  rw [rec_price j h]
  omega

theorem mono (h : i ≤ j) : denomination i ≤ denomination j := by
  induction h with
  | refl => exact Int.le_refl _
  | @step j _ ih =>
    by_cases z : j = 0
    · subst j; exact ih
    · exact Int.le_trans ih (Int.le_of_lt (inc j (by omega)))

end NoSplit



namespace NoSplit
variable {x : Board} {i j k n : Nat}

def Capped (x : Board) := ∀ i : Nat, 3 ≤ i → x i ≤ (i : Int)

structure Blocked (x : Board) : Prop where
  good : Good x
  cap : Capped x
  dummy : x 0 = 0
  exhausted : x 1 = 0
  threes : x 2 = 3

theorem Blocked.initial (a : Blocked x) : dot denomination x 3 = 6 := by
  simp [dot, a.dummy, a.exhausted, a.threes, denomination]

theorem full_price (j : Nat) (h : 3 ≤ j) :
    denomination (j+1) = (j : Int) * denomination j + denomination (j-1) := by
  rw [rec_price _ (by omega)]
  have e : prev j = j-1 := Nat.max_eq_right (by omega)
  rw [e]

theorem Blocked.bounds (a : Blocked x) (h : 3 ≤ k) :
    6 ≤ dot denomination x k ∧
    dot denomination x k ≤ denomination k + denomination (k-1) - 1 := by
  induction h with
  | refl => rw [a.initial]; decide
  | @step k hk ih =>
    change 3 ≤ k at hk
    rw [dot, full_price k hk, show k.succ - 1 = k from rfl]
    have lg := a.good k
    have hg := a.cap k hk
    have p := positive k
    have := Int.mul_nonneg lg (show 0 ≤ denomination k by omega)
    have := Int.mul_le_mul_of_nonneg_right hg (show 0 ≤ denomination k by omega)
    omega

theorem next_gap (j : Nat) (h : 3 ≤ j) :
    denomination (j+1) + denomination j - 1 < denomination (j+2) := by
  have p := positive (j+1)
  have b := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ ((j+1 : Nat) : Int) by omega)
    (show 0 ≤ denomination (j+1) by omega)
  rw [Int.one_mul] at b
  rw [show j+2 = j+1+1 by omega, full_price (j+1) (by omega), Nat.add_sub_cancel]
  omega

/-- No sum with exactly three twos, zero units and all larger digits
    within their caps can be a term of the recurrence. -/
theorem Blocked.not_term (a : Blocked x) (hk : 3 ≤ k) (n : Nat) :
    dot denomination x k ≠ denomination n := by
  induction hk generalizing n with
  | refl =>
    rw [a.initial]
    by_cases le : n ≤ 3
    · have := mono le
      have : denomination 3 = 5 := by decide
      omega
    · have := mono (show 4 ≤ n by omega)
      have : denomination 4 = 17 := by decide
      omega
  | @step k hk ih =>
    change 3 ≤ k at hk
    intro eq
    change dot denomination x (k+1) = denomination n at eq
    by_cases low : x k = 0
    · rw [dot, low, Int.zero_mul, Int.add_zero] at eq
      exact ih n eq
    have g := a.good k
    have p := positive k
    have coef := Int.mul_le_mul_of_nonneg_right (show 1 ≤ x k by omega)
      (show 0 ≤ denomination k by omega)
    rw [Int.one_mul] at coef
    have before := a.bounds hk
    have after := a.bounds (show 3 ≤ k+1 by omega)
    rw [Nat.add_sub_cancel] at after
    have bigger : k < n := by
      apply Nat.lt_of_not_ge
      intro le
      have := mono le
      rw [dot] at eq
      omega
    have small : n < k+2 := by
      apply Nat.lt_of_not_ge
      intro le
      have := mono le
      have := next_gap k hk
      omega
    have en : n = k+1 := by omega
    subst n
    rw [dot, full_price k hk] at eq
    have hit : x k = (k : Int) := by
      have := a.cap k hk
      apply Classical.byContradiction
      intro ne
      have bound := Int.mul_le_mul_of_nonneg_right (show x k + 1 ≤ (k : Int) by omega)
        (show 0 ≤ denomination k by omega)
      rw [Int.add_mul, Int.one_mul] at bound
      omega
    rw [hit] at eq
    exact ih (k-1) (by omega)

theorem obstruction (a : Blocked x) (r : Represents x (denomination n)) : False := by
  obtain ⟨k,t⟩ := r
  exact a.not_term (k := k+3) (by omega) n (t _ (by omega))

end NoSplit
