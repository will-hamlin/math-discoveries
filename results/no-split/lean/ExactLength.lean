import Force

namespace NoSplit

/-- The number of combines required to build a term from units. -/
def price : Nat → Int
  | 0 => 0
  | 1 => 0
  | j+2 => (↑j+1) * price (j+1) + price j + 1

def Account (x : Board) (t : Int) := ∃ k, ∀ u, k ≤ u → dot price x u = t

variable {x : Board} {i j n k : Nat} {d : Bool} {t : Int}

theorem price_succ (i : Nat) (hi : 1 ≤ i) :
    price (i+1) = (i : Int)*price i + price (prev i) + 1 := by
  cases i with
  | zero => omega
  | succ i =>
    rw [price]
    cases i with
    | zero => rfl
    | succ i =>
      have p : prev (i+1+1) = i+1 := Nat.max_eq_right (by omega)
      simp only [p, Int.natCast_succ]

theorem Account.raise (z : Account x t) (a : Active x i) : Account (step x i) (t+1) := by
  obtain ⟨k,h⟩ := z
  refine ⟨k+i+2, fun n b => ?_⟩
  have := a.1
  have small : prev i < n := by unfold prev; omega
  rw [dot_step, h _ (by omega), if_pos (by omega), if_pos (by omega), if_pos small,
    price_succ i a.1]
  omega

theorem start_account (n : Int) : Account (start n) 0 := by
  refine ⟨2, fun k h => ?_⟩
  change dot price (single 1 n) k = 0
  rw [dot_single,if_pos (by omega)]
  simp [price]

theorem positive_value (g : Good x) (k : Nat) : 0 ≤ dot denomination x k := by
  induction k with
  | zero => exact Int.le_refl _
  | succ k ih =>
    rw [dot]
    exact Int.add_nonneg ih (Int.mul_nonneg (g _) (Int.le_trans (by decide) (positive _)))

theorem zero_value (g : Good x) (h : dot denomination x k = 0) : dot price x k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [dot] at h ⊢
    have a := positive_value g k
    have b := g k
    have c := positive k
    have lower := Int.mul_le_mul_of_nonneg_left c b
    rw [Int.mul_one] at lower
    have z : x k = 0 := by omega
    rw [z, Int.zero_mul, Int.add_zero] at h ⊢
    exact ih h

theorem term_prefix (e : Terminal x) (zero : x 0 = 0) (i : Nat) :
    dot denomination x i < denomination i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    cases i with
    | zero => simp [dot,denomination]
    | succ i =>
      by_cases first : i = 0
      · subst i
        simp [dot,zero,denomination]
      by_cases low : i = 1
      · subst i
        have cap : x 1 < 2 := Int.lt_of_not_ge fun h => e.1 1 ⟨by decide,h⟩
        simp [dot,zero,denomination]
        omega
      have big : 2 ≤ i := by omega
      have p := positive i
      have cap : x i ≤ (i : Int) := Int.le_of_not_gt (fun h => e.2 i ⟨big,h⟩)
      rw [dot, rec_price i (by omega), show prev i = i-1 from Nat.max_eq_right (by omega)]
      by_cases eq : x i = (i : Int)
      · have gap : x (i-1) ≤ 0 := by
          apply Int.le_of_not_gt
          intro high
          exact e.1 i ((active_iff x big).mpr ⟨by omega,by omega⟩)
        have v := ih (i-1) (by omega)
        have top : dot denomination x i = dot denomination x (i-1) +
            x (i-1)*denomination (i-1) := by
          have h := dot.eq_2 denomination x (i-1)
          rwa [show (i-1).succ = i by omega] at h
        have a := Int.mul_le_mul_of_nonneg_right gap
          (show 0 ≤ denomination (i-1) from Int.le_trans (by decide) (positive _))
        rw [Int.zero_mul] at a
        rw [eq]
        omega
      · have v := ih i (by omega)
        have a := Int.mul_le_mul_of_nonneg_right (show x i + 1 ≤ (i : Int) by omega)
          (show 0 ≤ denomination i by omega)
        rw [Int.add_mul, Int.one_mul] at a
        have := positive (i-1)
        omega

theorem account_at_end (g : Good x) (z : x 0 = 0) (e : Terminal x) (hn : 1 ≤ n)
    (r : Represents x (denomination n)) (a : Account x t) : t = price n := by
  have fixed : ∀ k, n+1 ≤ k → dot denomination x k = denomination n →
      dot price x k = price n := by
    intro k low
    induction low with
    | refl =>
      intro h
      rw [dot] at h ⊢
      have v := term_prefix e z n
      have pos := positive n
      have nn := g n
      have b := positive_value g n
      have one : x n = 1 := by
        by_cases eq : x n = 0
        · rw [eq, Int.zero_mul] at h
          omega
        by_cases hi : 2 ≤ x n
        · have := Int.mul_le_mul_of_nonneg_right hi (show 0 ≤ denomination n by omega)
          omega
        omega
      rw [one, Int.one_mul] at h ⊢
      rw [zero_value g (by omega), Int.zero_add]
    | @step j low ih =>
      intro h
      rw [dot] at h ⊢
      have hi := Int.lt_of_lt_of_le (inc n hn) (mono low)
      have b := positive_value g j
      have nn := g j
      have none : x j = 0 := by
        apply Classical.byContradiction
        intro ne
        have p := positive j
        have bottom := Int.mul_le_mul_of_nonneg_right (show 1 ≤ x j by omega)
          (show 0 ≤ denomination j by omega)
        rw [Int.one_mul] at bottom
        omega
      rw [none,Int.zero_mul,Int.add_zero] at h ⊢
      exact ih h
  obtain ⟨i, value⟩ := r
  obtain ⟨j, account⟩ := a
  rw [← account (i+j+n+1) (by omega)]
  exact fixed _ (by omega) (value _ (by omega))

/-- A finite strategy tree in which every leaf has the prescribed depth. -/
inductive Exact : Bool → Board → Int → Prop where
  | done {turn : Bool} {y : Board} (endgame : Terminal y) : Exact turn y 0
  | play {turn : Bool} {y : Board} {t : Int}
      (blocked : turn = false → ∀ j, ¬Split y j)
      (exists_move : ∃ i, Choice turn y i)
      (continue_all : ∀ i, Choice turn y i → Exact (!turn) (step y i) t) :
      Exact turn y (t+1)

theorem Forces.exact (v : Forces d x) (g : Good x) (z : x 0 = 0) (hn : 1 ≤ n)
    (r : Represents x (denomination n)) (a : Account x t) : Exact d x (price n - t) := by
  induction v generalizing t with
  | done e =>
    rw [account_at_end g z e hn r a, Int.sub_self]
    exact .done e
  | @play turn y blocked ex _ ih =>
    rw [show price n - t = price n - (t+1) + 1 by omega]
    refine .play blocked ex (fun i ch => ?_)
    have pos := ch.1.1
    have zero : step y i 0 = 0 := by
      simp only [step, change, single, z, prev]
      grind
    exact ih i ch (step_good g ch.1) zero (r.step_rep ch.1) (a.raise ch.1)

theorem exact_length (n : Nat) (hn : 1 ≤ n) (d : Bool) :
    Exact d (start (denomination n)) (price n) := by
  have g := initial d n
  simpa using (conjecture_6_7 n d).exact g.good g.dummy hn (start_rep _) (start_account _)

end NoSplit



namespace NoSplit

def odds (i : Nat) : Int :=
  if i%8 = 2 ∨ i%8 = 3 ∨ i%8 = 4 ∨ i%8 = 7 then 1 else 0

theorem parity (n : Nat) : price n % 2 = odds n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 | 1 => rfl
    | i+2 =>
      rw [price, Int.add_emod, Int.add_emod _ (price i) 2, Int.mul_emod, ih (i+1) (by omega),
        ih i (by omega)]
      unfold odds
      have cases8 : i % 8 = 0 ∨ i % 8 = 1 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨
          i % 8 = 4 ∨ i % 8 = 5 ∨ i % 8 = 6 ∨ i % 8 = 7 := by omega
      rcases cases8 with e|e|e|e|e|e|e|e
      all_goals
        have e1 : (i+1)%8 = (i%8+1)%8 := by omega
        have e2 : (i+2)%8 = (i%8+2)%8 := by omega
        have ep : ((i : Int)+1)%2 = (((i%8 : Nat) : Int)+1)%2 := by omega
        rw [e1, e2, ep, e]
        decide

theorem winner (n : Nat) (h : 1 ≤ n) :
    let first := decide (n%8 = 2 ∨ n%8 = 3 ∨ n%8 = 4 ∨ n%8 = 7)
    Exact first (start (denomination n)) (price n) ∧
      (first = true ↔ price n % 2 = 1) := by
  dsimp only
  refine ⟨exact_length _ h _, ?_⟩
  rw [parity]
  simp [odds]
  grind

end NoSplit
