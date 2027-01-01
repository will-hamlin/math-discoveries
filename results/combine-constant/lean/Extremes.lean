import Enclosure


namespace NoSplit

variable {i j r : Nat}

def best : Nat → Int
  | 0 => 0
  | 1 => 1
  | k+2 => (k : Int)+1

theorem saves_more (h : i+2 < j) :
    err (i+2) j < best (i+1) * err (i+1) j := by
  match i with
  | 0 =>
    have p := positive_err (show 1 ≤ 2 by decide) h
    have a := (enclosure (show 2 ≤ j by omega)).2
    have b := positive j
    simp [best, err, price, denomination] at p a ⊢
    omega
  | 1 =>
    have a := (enclosure (show 4 ≤ j by omega)).2
    have b := positive j
    simp [best, err, price, denomination] at a ⊢
    omega
  | k+2 =>
    let x := err (k+4) j
    let y := err (k+3) j
    let z := err (k+2) j
    let A := denomination j
    have b : 1 ≤ A := positive j
    have s : ((k : Int)+4)*x < A := by
      have d := (enclosure (show k+4 ≤ j by omega)).2
      have := positive (k+4)
      simp only [Int.natCast_succ] at d
      change ((k : Int)+4)*err (k+4) j < denomination j
      grind
    have u : ((k : Int)+2)*z ≤ A := by
      have d := (enclosure (show k+2 ≤ j by omega)).2
      have := positive (k+2)
      simp only [Int.natCast_succ] at d
      unfold z A
      grind
    have v : A ≤ ((k : Int)+3)*y + z := by
      have d := err_left (k+2) j
      have c := err_nonneg (show k+4 ≤ j by omega)
      simp only [Int.natCast_succ] at d
      unfold y z A
      grind
    have w := Int.mul_le_mul_of_nonneg_left v (show 0 ≤ (k : Int)+2 by omega)
    have a := Int.mul_nonneg (show (0 : Int) ≤ k by omega) (show 0 ≤ A by omega)
    have t : A ≤ ((k : Int)+3)*(((k : Int)+2)*y) := by grind
    have c : 0 ≤ x := err_nonneg (by omega)
    apply Int.lt_of_not_ge
    intro e
    have f : ((k : Int)+2)*y ≤ x := by
      rw [best.eq_3 (k+1), Int.natCast_succ] at e
      change ((k : Int)+2)*err (k+3) j ≤ err (k+4) j
      grind
    have g := Int.mul_le_mul_of_nonneg_left f (show 0 ≤ (k : Int)+3 by omega)
    grind

def Legal (x : Board) (r : Nat) :=
  ∀ i, 1 ≤ i → i ≤ r → 0 ≤ x i ∧ x i ≤ (i : Int) ∧
    (i ≥ 2 → x i = (i : Int) → x (i-1) = 0)

def excess (x : Board) (j : Nat) : Nat → Int
  | 0 => 0
  | i+1 => excess x j i + x (i+1) * err (i+1) j

theorem admissible (r : Nat) : Legal best r := by
  intro i lo hi
  cases i with
  | zero => omega
  | succ i =>
    cases i with
    | zero => simp [best]
    | succ i =>
      rw [best]
      omega

end NoSplit



namespace NoSplit
variable {x : Board} {i j r : Nat}

theorem Legal.trunc (g : Legal x r) (b : i ≤ r) : Legal x i :=
  fun t lo hi => g t lo (Nat.le_trans hi b)

theorem largest (g : Legal x r) (h : r < j) :
    excess x j r ≤ excess best j r ∧
    (excess x j r = excess best j r → ∀ t, 1 ≤ t → t ≤ r → x t = best t) := by
  induction r using Nat.strongRecOn with
  | ind r ih =>
    cases r with
    | zero =>
      refine ⟨Int.le_refl _, ?_⟩
      intro _ t a b
      omega
    | succ r =>
      obtain ⟨lo,cap,adj⟩ := g (r+1) (by omega) (by omega)
      have p := positive_err (show 1 ≤ r+1 by omega) h
      by_cases ok : x (r+1) ≤ best (r+1)
      · obtain ⟨a,b⟩ := ih r (by omega) (g.trunc (by omega)) (by omega)
        have v := Int.mul_le_mul_of_nonneg_right ok (show 0 ≤ err (r+1) j by omega)
        simp only [excess.eq_2 x j r, excess.eq_2 best j r]
        refine ⟨by omega, ?_⟩
        intro e t ht top
        by_cases m : t ≤ r
        · exact b (by omega) t ht m
        have eq : t = r+1 := by omega
        rw [eq]
        apply Int.le_antisymm ok
        have c := Int.mul_le_mul_of_nonneg_left p (show 0 ≤ best (r+1) - x (r+1) by omega)
        simp only [Int.sub_mul, Int.mul_one] at c
        omega
      · cases r with
        | zero =>
          rw [best.eq_2] at ok
          omega
        | succ i =>
          have a := (ih i (by omega) (g.trunc (by omega)) (by omega)).1
          have b : err (i+1+1) j < best (i+1) * err (i+1) j := saves_more h
          have e : x (i+1+1) = (↑(i+2 : Nat) : Int) := by
            rw [best] at ok; omega
          have l : x (i+1) = 0 := adj (by omega) e
          have v : x (i+1+1) = best (i+1+1) + 1 := by rw [best]; omega
          simp only [excess, l, Int.zero_mul, v, Int.add_mul, Int.one_mul]
          omega

theorem uniform (g : Legal x r) (h : r < j) :
    0 ≤ excess x j r ∧ excess x j r ≤ (r : Int)*denomination j := by
  induction r with
  | zero => simp [excess]
  | succ r ih =>
    have e := ih (g.trunc (by omega)) (by omega)
    have a := g (r+1) (by omega) (by omega)
    have b := enclosure (show r+1 ≤ j by omega)
    have c := positive (r+1)
    have l := Int.mul_nonneg a.1 b.1
    have w := Int.mul_le_mul_of_nonneg_right a.2.1 b.1
    rw [excess, Int.natCast_succ, Int.add_mul, Int.one_mul]
    omega

theorem cost_identity (z : x 0 = 0) (j r : Nat) :
    excess x j r = dot denomination x (r+1)*price j - dot price x (r+1)*denomination j := by
  induction r with
  | zero => simp [excess,dot,z]
  | succ r ih =>
    rw [excess,ih,dot.eq_2 denomination x (r+1),dot.eq_2 price x (r+1)]
    unfold err
    grind

end NoSplit
