import Weights

namespace DigitLaw

theorem leading_zero (w : Weights) (n t : Nat) (h : t < a (n+1)) :
    score w (n+1) t = w (n+1) 0 * score w n t := by
  rw [score, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]

theorem trim_top (w : Weights) (n : Nat) :
    full w (n+1) = w (n+1) 0 * full w n + top w (n+1) := by
  have eq : a (n+1) + (a (n+2) - a (n+1)) = a (n+2) := by
    have : a (n+1) ≤ a (n+2) := a_grows (n+1)
    omega
  unfold top full
  rw [← sum_scale, ← sum_ext (f := score w (n+1)) (leading_zero w n),
    ← sum_add, eq]

theorem first (w : Weights) : full w 0 = 1 ∧ full w 1 = w 1 0 + w 1 1 := by
  simp [full,a,sum,score]

/-- Exact weighted tiling identity. The last digit is either a singleton or
part of the saturated pair (zero, largest possible digit). -/
theorem matching (w : Weights) (n : Nat) :
    full w (n+2) =
      sum (w (n+2)) (n+2) * full w (n+1) +
      (w (n+2) (n+2) * w (n+1) 0) * full w n := by
  have z : ∀ t, t < a (n+1) →
      score w (n+2) ((n+2)*a (n+2)+t) =
      w (n+2) (n+2) * w (n+1) 0 * score w n t := by
    intro t h
    have h' := Nat.lt_of_lt_of_le h (a_grows _)
    rw [quotient w (n+1) (n+2) t h', leading_zero _ _ _ h, Int.mul_assoc]
  unfold full
  rw [a.eq_3 (n+1), sum_add, block, sum_ext z, sum_scale]
  rfl

def plain : Weights := fun _ _ => 1

theorem unit_weight (n x : Nat) : score plain n x = 1 := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [score, ih]; simp [plain]

theorem totals (n : Nat) :
    full plain n = (a (n+1) : Int) ∧ top plain n = ((a (n+1)-a n : Nat) : Int) := by
  unfold full top
  exact ⟨(sum_ext (fun t _ => unit_weight n t)).trans (sum_one _),
    (sum_ext (fun t _ => unit_weight n (a n+t))).trans (sum_one _)⟩

def joint (u z : Int) : Weights := fun _ d => if d = 0 then z else u ^ d

theorem generating (u z : Int) (n : Nat) :
    full (joint u z) (n+2) =
      sum (joint u z (n+2)) (n+2) * full (joint u z) (n+1) +
      u^(n+2)*z*full (joint u z) n ∧
    full (joint u z) (n+1) = z * full (joint u z) n + top (joint u z) (n+1) := by
  constructor
  · rw [matching]
    simp only [joint, Nat.succ_ne_zero, ↓reduceIte]
  · exact trim_top _ _

end DigitLaw
