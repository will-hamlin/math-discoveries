import Cycle

/-! A bit set of 2^w positions stores a family of w-bit words.
In one operation we adjoin all immediate neighbors along a given axis.
All shifts operate on arbitrary-precision natural numbers. -/
namespace Rings.Packed

def bit (x i : Nat) : Prop := x.testBit i = true
instance (x i : Nat) : Decidable (bit x i) := inferInstanceAs (Decidable (_ = true))

def minus (x y : Nat) := x ^^^ (x &&& y)
@[simp] theorem band (x y i : Nat) : bit (x &&& y) i ↔ bit x i ∧ bit y i := by simp [bit]
@[simp] theorem bor (x y i : Nat) : bit (x ||| y) i ↔ bit x i ∨ bit y i := by simp [bit]
@[simp] theorem rem (x y i : Nat) : bit (minus x y) i ↔ bit x i ∧ ¬bit y i := by
  simp only [bit,minus,Nat.testBit_xor,Nat.testBit_and]
  cases x.testBit i <;> cases y.testBit i <;> decide
@[simp] theorem zero_b (i : Nat) : ¬bit 0 i := by simp [bit]
@[simp] theorem bit_unit (x i : Nat) : bit (2^x) i ↔ x=i := by simp [bit,Nat.testBit_two_pow]
@[simp] theorem bit_string (n i : Nat) : bit (2^n-1) i ↔ i<n := by simp [bit]
theorem bit_right (x i k : Nat) : bit (x >>> k) i ↔ bit x (k+i) := by
  simp [bit,Nat.testBit_shiftRight]
theorem bit_left (x i k : Nat) : bit (x <<< k) i ↔ k ≤ i ∧ bit x (i-k) := by
  simp [bit,Nat.testBit_shiftLeft]

def flip (x k : Nat) := x ^^^ 2^k

theorem flip_low {x k : Nat} (h : x.testBit k = false) : flip x k = 2^k+x := by
  induction k generalizing x with
  | zero =>
    apply Nat.eq_of_testBit_eq
    intro j
    rw [flip,Nat.testBit_xor,Nat.testBit_two_pow]
    cases j with
    | zero => rw [Nat.testBit_two_pow_add_eq,h]; rfl
    | succ j =>
      have mod : x%2=0 := by
        simp [Nat.testBit_zero] at h
        omega
      have e : (2^0+x)/2 = x/2 := by simp; omega
      simp [Nat.testBit_add_one,e]
  | succ k ih =>
    rw [Nat.testBit_add_one] at h
    apply Nat.eq_of_testBit_eq
    intro j
    rw [flip,Nat.testBit_xor,Nat.testBit_two_pow]
    cases j with
    | zero => simp [Nat.testBit_two_pow_add_gt (by omega : 0 < k+1)]
    | succ j =>
      have e : (2^(k+1)+x)/2 = 2^k + x/2 := by rw [Nat.pow_succ]; omega
      rw [Nat.testBit_add_one,Nat.testBit_add_one,e,← ih h]
      simp [flip,Nat.testBit_two_pow]

theorem flip_high {x k : Nat} (h : x.testBit k = true) :
    2^k ≤ x ∧ flip x k = x-2^k := by
  have e : (flip x k).testBit k = false := by simp [flip,h]
  have t := flip_low e
  have u : flip (flip x k) k = x := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [flip,Nat.testBit_xor]
    cases x.testBit i <;> cases (2^k).testBit i <;> decide
  rw [u] at t
  omega

@[simp] theorem flip_same (x k : Nat) : (flip x k).testBit k = !x.testBit k := by
  simp [flip]
theorem flip_other (x : Nat) {k j : Nat} (h : k ≠ j) :
    (flip x k).testBit j = x.testBit j := by simp [flip,h]

theorem below {x w i : Nat} (h : x < 2^w) (hi : w ≤ i) : x.testBit i = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) hi))

theorem flip_lt {x k w : Nat} (h : x < 2^w) (l : k < w) : flip x k < 2^w :=
  Nat.xor_lt_two_pow h (Nat.pow_lt_pow_right (by decide) l)

/-- Repeat a zero-axis block by doubling it as many times as needed. -/
def blocks (k : Nat) : Nat → Nat
  | 0 => 2^(2^k)-1
  | r+1 =>
    let t := blocks k r
    t ||| (t <<< 2^(k+1+r))

theorem blocks_iff (k r x : Nat) : bit (blocks k r) x ↔
    x < 2^(k+1+r) ∧ x.testBit k = false := by
  induction r generalizing x with
  | zero =>
    rw [blocks,bit_string,Nat.add_zero]
    constructor
    · intro h
      exact ⟨Nat.lt_trans h (Nat.pow_lt_pow_right (by decide) (by omega)),Nat.testBit_lt_two_pow h⟩
    · rintro ⟨h,e⟩
      apply Nat.lt_of_not_ge
      intro le
      have t := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt le h
      simp_all
  | succ r ih =>
    rw [blocks,bor,bit_left,ih,ih,← Nat.add_assoc,Nat.pow_succ]
    by_cases hl : 2^(k+1+r) ≤ x
    · have e : (x-2^(k+1+r)).testBit k = x.testBit k := by
        have u := Nat.testBit_two_pow_add_gt (by omega : k < k+1+r) (x-2^(k+1+r))
        rw [Nat.add_sub_cancel' hl] at u
        exact u.symm
      rw [e]
      cases x.testBit k <;> simp <;> omega
    · cases x.testBit k <;> simp [hl] <;> omega

def low (w k : Nat) := blocks k (w-(k+1))
def high (w k : Nat) := minus (2^(2^w)-1) (low w k)

theorem low_iff {k w : Nat} (l : k < w) (x : Nat) :
    bit (low w k) x ↔ x < 2^w ∧ x.testBit k = false := by
  rw [low,blocks_iff,Nat.add_sub_cancel' l]

theorem high_iff {k w : Nat} (l : k < w) (x : Nat) :
    bit (high w k) x ↔ x < 2^w ∧ x.testBit k = true := by
  rw [high,rem,bit_string,low_iff l]
  cases x.testBit k <;> simp

def push (w k : Nat) (direction : Bool) (f : Nat) :=
  if direction then (f <<< 2^k) &&& high w k else (f >>> 2^k) &&& low w k

theorem push_iff {x k w : Nat} (l : k < w) (b : Bool) (f : Nat) :
    bit (push w k b f) x ↔ x < 2^w ∧ x.testBit k = b ∧ bit f (flip x k) := by
  cases b with
  | false =>
    rw [push,if_neg (by decide),band,bit_right,low_iff l]
    by_cases h : x.testBit k = false
    · rw [flip_low h]; grind
    · simp [h]
  | true =>
    rw [push,if_pos rfl,band,bit_left,high_iff l]
    by_cases h : x.testBit k = true
    · rw [(flip_high h).2]
      have := (flip_high h).1
      grind
    · simp [h]

end Rings.Packed
