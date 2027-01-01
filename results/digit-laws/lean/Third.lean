import Gaps


namespace DigitLaw

/-- Suffix counts, with two extra boundary terms to make adjacent
identities uniform. -/
def R (n j : Nat) :=
  if j ≤ n then (right j (n-j)).1 else if j = n+1 then (-1 : Int) else (n : Int)+2

theorem pair_R (n j : Nat) (h : j ≤ n) : right j (n-j) = (R n j, R n (j+1)) := by
  unfold R
  rw [if_pos h]
  by_cases e : j = n
  · subst j; simp [right]
  · rw [if_pos (by omega), show n - j = (n-(j+1))+1 by omega]
    rw [right.eq_2]

theorem edge_R (n : Nat) :
    R n n = 1 ∧ R n (n+1) = -1 ∧ R n (n+2) = (n : Int)+2 := by
  simp [R,right] <;> omega

theorem law_R (n j : Nat) (h : j ≤ n) :
    R n j = ((j : Int)+1)*R n (j+1) + R n (j+2) := by
  by_cases e : j = n
  · subst j
    obtain ⟨a,b,c⟩ := edge_R n
    rw [a,b,c]
    grind
  · have t := pair_R n j h
    rw [show n-j = (n-(j+1))+1 by omega, right.eq_2,
      pair_R n (j+1) (by omega)] at t
    exact (congrArg Prod.fst t).symm

/-- A positive digit followed immediately by two zero digits, in
ascending order. The top digit is required positive by 'top'. -/
def skip (i : Nat) : Weights := fun u =>
  if u = i then positive else if i < u ∧ u ≤ i+2 then blank else fun _ => 1

theorem skipped (n i : Nat) (h : i+3 ≤ n) :
    top (skip (i+1)) n = width (i+1) * (R n (i+3)+R n (i+4)) := by
  let w := skip (i+1)
  have lo : full w (i+1) = width (i+1) := by
    apply exposed
    · simp [w,skip]
    · intro t p q
      unfold w skip
      rw [if_neg (by omega),if_neg (by omega)]
  have b : w (i+2) = blank := by
    unfold w skip
    rw [if_neg (by omega),if_pos (by omega)]
  have c : w (i+3) = blank := by
    unfold w skip
    rw [if_neg (by omega),if_pos (by omega)]
  have v : w (i+3) 0 = 1 := by rw [c]; rfl
  have free : ∀ u, i+3 < u → w u = fun _ => 1 := by
    intro u ht
    unfold w skip
    rw [if_neg (by omega),if_neg (by omega)]
  have p := plain_after w (i+2) (n-(i+3)) free
  change top w (i+3+(n-(i+3))) = full w (i+3)*(right (i+3) (n-(i+3))).1 +
    w (i+3) 0*full w (i+2)*(right (i+3) (n-(i+3))).2 at p
  rw [Nat.add_sub_of_le h, pair_R _ _ h, at_zero _ _ c, at_zero _ _ b, lo, v] at p
  change top w _ = _
  rw [p]
  grind

end DigitLaw



namespace DigitLaw

def residual (n i : Nat) : Int :=
  3 * ((a (i+1) : Int)*R n (i+1) + (a i : Int)*R n (i+2)) -
  ((a (i+1) : Int)*R n (i+3) + (a i : Int)*R n (i+4)) -
  3 * (a (i+1) : Int) * (R n (i+2) + R n (i+3))

theorem residual_start (n : Nat) (h : 2 ≤ n) : residual n 0 = width n := by
  have m := normalizer 0 (n-1)
  change width (1+(n-1)) = (a 2 : Int)*(right 1 (n-1)).1 +
    (a 1 : Int)*(right 1 (n-1)).2 at m
  rw [Nat.add_sub_of_le (by omega),pair_R _ _ (by omega)] at m
  have q := law_R n 1 (by omega)
  have v := law_R n 2 h
  rw [m]
  simp only [residual,a, Nat.zero_add, Nat.reduceAdd, Nat.reduceMul]
  grind

theorem residual_step (n i : Nat) (h : i+3 ≤ n) :
    residual n i - residual n (i+1) = 3*top (skip (i+1)) n := by
  have u := law_R n (i+1) (by omega)
  have v := law_R n (i+3) h
  rw [skipped _ _ h]
  simp only [residual,width,a.eq_3 i,Int.natCast_add,Int.natCast_one,Int.natCast_mul] at *
  grind

def longGaps (n : Nat) := sum (fun i => top (skip (i+1)) n) (n-2)

theorem telescope (n m : Nat) (h : m+2 ≤ n) :
    3*sum (fun i => top (skip (i+1)) n) m = width n - residual n m := by
  induction m with
  | zero => rw [sum,residual_start _ (by omega)]; omega
  | succ m ih =>
    rw [sum,Int.mul_add,ih (by omega),← residual_step n m (by omega)]
    omega

theorem third (m : Nat) :
    3*longGaps (m+2) =
      width (m+2) - 3*(a (m+2) : Int) + ((m : Int)+4)*(a m : Int) - (a (m+1) : Int) := by
  have u := law_R (m+2) (m+1) (by omega)
  obtain ⟨x,y,z⟩ := edge_R (m+2)
  unfold longGaps
  rw [Nat.add_sub_cancel, telescope _ _ (by omega)]
  simp only [residual,a.eq_3 m, Int.natCast_add,Int.natCast_one,Int.natCast_mul] at *
  grind

theorem third_bound (m : Nat) :
    0 < width (m+2) - 3*longGaps (m+2) ∧
    ((m : Int)+1)*(width (m+2) - 3*longGaps (m+2)) ≤ 3*width (m+2) := by
  rw [third]
  have t : (a (m+1) : Int) ≤ ((m : Int)+1)*(a m : Int) := by
    cases m with
    | zero => decide
    | succ i =>
      have := a_grows i
      rw [a.eq_3 i, Int.natCast_add, Int.natCast_mul, Int.add_mul, Int.one_mul]
      omega
  have v : (m : Int)*(a m : Int) ≤ (m : Int)*(a (m+1) : Int) :=
    Int.mul_le_mul_of_nonneg_left (by have := a_grows m; omega) (by omega)
  have p := a_pos m
  have w := a_grows m
  have y : (0 : Int) ≤ (m : Int)*(a (m+1) : Int) :=
    Int.mul_nonneg (by omega) (by omega)
  have s : 0 < 3*(a (m+2) : Int) - ((m : Int)+4)*(a m : Int) + (a (m+1) : Int) := by
    rw [a.eq_3 m, Int.natCast_add, Int.natCast_mul, Int.natCast_succ]
    grind
  have q : 3*(a (m+2) : Int) - ((m : Int)+4)*(a m : Int) + (a (m+1) : Int) ≤
      3*(a (m+2) : Int) := by grind
  have b := Int.mul_le_mul_of_nonneg_left q (show 0 ≤ (m : Int)+1 by omega)
  constructor
  · omega
  · unfold width
    rw [a.eq_3 (m+1), Int.natCast_add, Int.natCast_mul, Int.natCast_succ, Int.natCast_succ]
    grind

end DigitLaw
