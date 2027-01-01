import Matching

namespace DigitLaw

/-- At positions j and j+1 in the backward recurrence from n=j+d. -/
def right : Nat → Nat → Int × Int
  | _, 0 => (1,-1)
  | j, d+1 =>
    let b := right (j+1) d
    (((j : Int)+1)*b.1 + b.2, b.1)

theorem plain_after (w : Weights) (j d : Nat)
    (h : ∀ i, j+1 < i → w i = fun _ => 1) :
    top w (j+1+d) =
      full w (j+1)*(right (j+1) d).1 +
      w (j+1) 0 * full w j * (right (j+1) d).2 := by
  induction d generalizing j with
  | zero =>
    have := trim_top w j
    simp only [Nat.add_zero, right]
    grind
  | succ d ih =>
    have a := ih (j+1) (fun i hi => h i (by omega))
    have b := matching w j
    rw [h _ (by omega), sum_one] at b
    rw [show j+1+(d+1) = j+1+1+d by omega, a, right.eq_2]
    simp only [h (j+1+1) (by omega)]
    simp only [Int.natCast_succ] at *
    grind

def width (n : Nat) : Int := (a (n+1) : Int) - a n

theorem counts (n : Nat) : top plain n = width n := by
  rw [(totals n).2, Int.natCast_sub (a_grows _)]
  rfl

theorem normalizer (j d : Nat) :
    width (j+1+d) = (a (j+2) : Int)*(right (j+1) d).1 +
      (a (j+1) : Int)*(right (j+1) d).2 := by
  rw [← counts, plain_after plain j d (by intro; intro; rfl),
    (totals _).1, (totals _).1]
  simp [plain]

/-- Determinant identity for the backward counts and *any* adjoint solution.
Used with the modified Bessel sequence in the written proof. -/
theorem casoratian (b : Nat → Int) (j d : Nat)
    (law : ∀ i, b i = ((i : Int)+1)*b (i+1) + b (i+2)) :
    (right j d).1*b (j+1) - (right j d).2*b j =
      (-1 : Int)^d * (b (j+d) + b (j+d+1)) := by
  induction d generalizing j with
  | zero => simp [right]; grind
  | succ d ih =>
    have x := ih (j+1)
    have y := law j
    rw [right.eq_2, Int.pow_succ, show j+(d+1)=j+1+d by omega]
    grind

end DigitLaw
