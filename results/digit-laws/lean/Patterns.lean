import Suffix

namespace DigitLaw

def positive : Nat → Int := fun d => if d = 0 then 0 else 1
def blank : Nat → Int := fun d => if d = 0 then 1 else 0

def gap (i j : Nat) : Weights := fun u =>
  if u = i ∨ u = j then positive else
  if i < u ∧ u < j then blank else fun _ => 1

theorem sum_weights (u : Nat) :
    sum positive (u+1) = (u : Int) ∧ sum blank (u+1) = 1 := by
  induction u with
  | zero => simp [sum,positive,blank]
  | succ u ih =>
    rw [sum.eq_2 positive (u+1), sum.eq_2 blank (u+1), ih.1, ih.2]
    simp [positive,blank]

theorem free_prefix (w : Weights) (n : Nat)
    (h : ∀ t, 1 ≤ t → t ≤ n → w t = fun _ => 1) :
    full w n = (a (n+1) : Int) := by
  have s : ∀ t, t ≤ n → ∀ x, score w t x = 1 := by
    intro t
    induction t with
    | zero => intro _ _; rfl
    | succ t ih =>
      intro le x
      rw [score, ih (by omega), h _ (by omega) le]
      rfl
  unfold full
  exact (sum_ext (fun t _ => s _ (Nat.le_refl _) t)).trans (sum_one _)

theorem exposed (w : Weights) (i : Nat)
    (u : w (i+1) = positive)
    (h : ∀ t, 1 ≤ t → t ≤ i → w t = fun _ => 1) :
    full w (i+1) = width (i+1) := by
  cases i with
  | zero =>
    rw [(first w).2, u]
    decide
  | succ i =>
    have h₀ := free_prefix w (i+1) h
    have h₁ := free_prefix w i (fun t p q => h t p (by omega))
    rw [matching, u, (sum_weights _).1, h₀, h₁, h (i+1) (by omega) (by omega)]
    unfold width
    rw [a.eq_3 (i+1)]
    simp only [positive, Nat.succ_ne_zero, ↓reduceIte, Int.natCast_add,
      Int.natCast_mul, Int.natCast_one]
    grind

theorem at_zero (w : Weights) (i : Nat) (h : w (i+2) = blank) :
    full w (i+2) = full w (i+1) := by
  rw [matching, h, (sum_weights _).2]
  simp [blank]

theorem across (i j t : Nat) (lo : i+1 ≤ t) (hi : t < j) :
    full (gap (i+1) j) t = width (i+1) := by
  induction lo with
  | refl =>
    apply exposed
    · simp [gap]
    · intro u p q
      unfold gap
      split <;> try split
      all_goals first | rfl | omega
  | @step t le ih =>
    change i+1 ≤ t at le
    have z : gap (i+1) j (t+1) = blank := by
      unfold gap
      rw [if_neg (by omega),if_pos (by omega)]
    obtain ⟨k, rfl⟩ : ∃ k, t = k+1 := ⟨t-1, by omega⟩
    rw [at_zero _ _ z, ih (by omega)]

end DigitLaw
