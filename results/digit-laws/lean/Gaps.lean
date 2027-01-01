import Patterns


namespace DigitLaw

theorem gap_total (i j d : Nat) (h : i+1 < j+2) :
    top (gap (i+1) (j+2)) (j+2+d) =
      width (i+1) * (if i = j then (j : Int)+1 else (j : Int)+2) * (right (j+2) d).1 := by
  let w := gap (i+1) (j+2)
  have free : ∀ u, j+2 < u → w u = fun _ => 1 := by
    intro u ht
    unfold w gap
    rw [if_neg (by omega), if_neg (by omega)]
  have up : w (j+2) = positive := by simp [w,gap]
  have z : w (j+2) 0 = 0 := by rw [up]; rfl
  have p : w (j+2) (j+2) = 1 := by rw [up]; rfl
  have before : full w (j+1) = width (i+1) := across _ _ _ (by omega) (by omega)
  have mid : full w (j+2) =
      width (i+1) * (if i = j then (j : Int)+1 else (j : Int)+2) := by
    rw [matching, p, up, (sum_weights _).1,before]
    by_cases equal : i = j
    · have zero : w (j+1) 0 = 0 := by simp [w,gap,equal,positive]
      rw [zero, if_pos equal, Int.natCast_succ]
      grind
    · have one : w (j+1) 0 = 1 := by
        unfold w gap
        rw [if_neg (by omega),if_pos (by omega)]
        rfl
      have mid' : full w j = width (i+1) := across _ _ _ (by omega) (by omega)
      rw [one, mid', if_neg equal, Int.natCast_succ]
      grind
  change top w _ = _
  rw [plain_after w (j+1) d free, z, mid, Int.zero_mul, Int.zero_mul, Int.add_zero]

end DigitLaw



namespace DigitLaw

def emptyAt (j : Nat) : Weights := fun i =>
  if i = j then blank else fun _ => 1

theorem zero_total (j d : Nat) :
    top (emptyAt (j+1)) (j+1+d) =
      (a (j+1) : Int) * ((right (j+1) d).1 + (right (j+1) d).2) := by
  let w := emptyAt (j+1)
  have b : w (j+1) = blank := if_pos rfl
  have c : w (j+1) 0 = 1 := by rw [b]; rfl
  have p : full w j = (a (j+1) : Int) :=
    free_prefix _ _ (fun t _ h => if_neg (by omega))
  have q : full w (j+1) = full w j := by
    cases j with
    | zero =>
      rw [(first w).2,b,(first w).1]
      decide
    | succ i => exact at_zero _ _ b
  have free : ∀ i, j+1 < i → w i = fun _ => 1 :=
    fun i h => if_neg (by omega)
  change top w _ = _
  rw [plain_after w j d free, c, q, p]
  grind

theorem normalized_error (b : Nat → Int) (j d : Nat)
    (law : ∀ i, b i = ((i : Int)+1)*b (i+1) + b (i+2)) :
    (right (j+1) d).1 * ((a (j+2) : Int)*b (j+1) + (a (j+1) : Int)*b (j+2)) -
      width (j+1+d) * b (j+1) =
        (a (j+1) : Int) * ((-1 : Int)^d * (b (j+1+d) + b (j+1+d+1))) := by
  rw [normalizer, ← casoratian b (j+1) d law]
  grind

end DigitLaw
