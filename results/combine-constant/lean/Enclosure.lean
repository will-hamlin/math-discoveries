import ExactLength


/-! Integer enclosures of every later convergent. All ratios have positive
denominator. No division or floating point occurs in these statements. -/
namespace NoSplit

variable {i j k : Nat}

def err (i j : Nat) : Int := denomination i * price j - price i * denomination j

def delta (i : Nat) : Int := err i (i+1)

theorem delta_rec (i : Nat) : delta (i+1) = denomination (i+1) - delta i := by
  unfold delta err
  rw [price.eq_3 i,denomination.eq_3 i]
  grind

theorem signs (i : Nat) : 0 ≤ delta i ∧ delta i ≤ denomination i := by
  induction i with
  | zero => decide
  | succ i ih =>
    have m := mono (show i ≤ i+1 by omega)
    rw [delta_rec]
    omega

theorem strict_delta (h : 1 ≤ i) : 1 ≤ delta i := by
  cases i with
  | zero => omega
  | succ i =>
    by_cases z : i = 0
    · subst i; decide
    rw [delta_rec]
    have := inc i (by omega)
    have := signs i
    omega

theorem err_right (i j : Nat) :
    err i (j+2) = ((j : Int)+1)*err i (j+1) + err i j + denomination i := by
  unfold err
  rw [price.eq_3 j,denomination.eq_3 j]
  grind

theorem err_left (i j : Nat) :
    err (i+2) j = ((i : Int)+1)*err (i+1) j + err i j - denomination j := by
  unfold err
  rw [price.eq_3 i,denomination.eq_3 i]
  grind

theorem eq_err (i : Nat) : err i i = 0 := by unfold err; grind

theorem err_nonneg (h : i ≤ j) : 0 ≤ err i j := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases z : j = i
    · rw [z, eq_err]; exact Int.le_refl _
    by_cases t : j = i+1
    · rw [t]; exact (signs i).1
    obtain ⟨r, rfl⟩ : ∃ r, j = r+2 := ⟨j-2, by omega⟩
    rw [err_right]
    have := Int.mul_nonneg (show 0 ≤ (r : Int)+1 by omega) (ih (r+1) (by omega) (by omega))
    have := ih r (by omega) (by omega)
    have := positive i
    omega

end NoSplit


namespace NoSplit

variable {i j : Nat}

/-- The slack left at the first step is enough to absorb every later
inhomogeneous term. -/
theorem slack (i : Nat) :
    denomination i ≤ denomination (i+1) - (i : Int)*delta i := by
  match i with
  | 0 | 1 | 2 | 3 | 4 => decide
  | k+5 =>
    have v := Int.mul_le_mul_of_nonneg_left (signs (k+3)).2
      (show 0 ≤ (k : Int)+5 by omega)
    have w := Int.mul_nonneg (show (0 : Int) ≤ k by omega)
      (show 0 ≤ denomination (k+3) from Int.le_trans (by decide) (positive _))
    have t := positive (k+2)
    rw [delta_rec (k+4), delta_rec (k+3), denomination.eq_3 (k+4),
      denomination.eq_3 (k+3), denomination.eq_3 (k+2)]
    simp only [Int.natCast_succ, Int.natCast_zero]
    grind

theorem slack_step (i j : Nat) :
    denomination (j+2) - (i : Int)*err i (j+2) =
      ((j : Int)+1)*(denomination (j+1) - (i : Int)*err i (j+1)) +
      (denomination j - (i : Int)*err i j) - (i : Int)*denomination i := by
  rw [err_right, denomination.eq_3 j]
  grind

theorem enclosure (h : i ≤ j) :
    0 ≤ err i j ∧ (i : Int)*err i j + denomination i ≤ denomination j := by
  refine ⟨err_nonneg h, ?_⟩
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases z : j = i
    · rw [z, eq_err, Int.mul_zero, Int.zero_add]
      exact Int.le_refl _
    by_cases t : j = i+1
    · rw [t]
      have := slack i
      unfold delta at this
      omega
    obtain ⟨r, rfl⟩ : ∃ r, j = r+2 := ⟨j-2, by omega⟩
    have h₀ := ih r (by omega) (by omega)
    have h₁ := ih (r+1) (by omega) (by omega)
    have v := Int.mul_le_mul_of_nonneg_left
      (show denomination i ≤ denomination (r+1) - (i : Int)*err i (r+1) by omega)
      (show 0 ≤ (r : Int)+1 by omega)
    have w := Int.mul_le_mul_of_nonneg_right (show (i : Int) ≤ (r : Int)+1 by omega)
      (show 0 ≤ denomination i from Int.le_trans (by decide) (positive _))
    have := slack_step i r
    omega

theorem positive_err (hi : 1 ≤ i) (h : i < j) : 1 ≤ err i j := by
  by_cases t : j = i+1
  · rw [t]; exact strict_delta hi
  obtain ⟨r, rfl⟩ : ∃ r, j = r+2 := ⟨j-2, by omega⟩
  have a := err_nonneg (show i ≤ r by omega)
  have b := Int.mul_nonneg (show 0 ≤ (r : Int)+1 by omega)
    (err_nonneg (show i ≤ r+1 by omega))
  rw [err_right]
  have := positive i
  omega

/-- Explicit Cauchy modulus. A tolerance of 1/q already holds at index q. -/
theorem uniform_tail (h : i ≤ j) :
    price i * denomination j ≤ denomination i * price j ∧
    (i : Int)*(denomination i * price j - price i * denomination j) <
      denomination i * denomination j := by
  have e := enclosure h
  unfold err at e
  have a := Int.mul_le_mul_of_nonneg_right (positive i)
    (show 0 ≤ denomination j from Int.le_trans (by decide) (positive _))
  rw [Int.one_mul] at a
  have := positive i
  omega

end NoSplit
