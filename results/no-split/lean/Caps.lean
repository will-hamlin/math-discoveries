import Board

namespace NoSplit

/-- True for the player following the published strategy. The priority key
    on non-unit combines is 3,2,4,5,... . C1 is considered last. -/
def key (i : Nat) := if i = 3 then 0 else if i = 2 then 1 else i

def Choice (turn : Bool) (x : Board) (i : Nat) :=
  Active x i ∧ (turn = true → ∀ j, 2 ≤ j → Active x j → 2 ≤ i ∧ key i ≤ key j)

def extra (turn : Bool) : Int := if turn then 1 else 0

structure Inv (turn : Bool) (x : Board) : Prop where
  good : Good x
  dummy : x 0 = 0
  cap : Capped x
  twice : x 2 ≤ 2 + extra turn
  band : ∀ j, 3 ≤ j → Active x j → below x j ≤ (j : Int) - 2 + extra turn

variable {x : Board} {i j u n : Nat} {d : Bool}

theorem extra_bounds (d : Bool) : 0 ≤ extra d ∧ extra d ≤ 1 := by cases d <;> decide

theorem active_iff (x : Board) (h : 2 ≤ i) :
    Active x i ↔ (i : Int) ≤ x i ∧ 1 ≤ x (i-1) := by
  simp [Active,show i ≠ 1 by omega,show 1 ≤ i by omega]

theorem piece (x : Board) (i : Nat) (h : 2 ≤ i) :
    below x (i+1) = below x i + x i := by
  simp [below,dot,weight,h]

theorem below_three (x : Board) : below x 3 = x 2 := by
  simp [below,dot,weight]

theorem nonneg (g : Good x) (j : Nat) : 0 ≤ below x j := by
  induction j with
  | zero => simp [below, dot]
  | succ j ih =>
    unfold below at *
    rw [dot]
    exact Int.add_nonneg ih (Int.mul_nonneg (g j) (by unfold weight; split <;> decide))

theorem prior_two (g : Good x) (h : 3 ≤ i) : x i + x (i-1) ≤ below x (i+1) := by
  rw [piece _ i (by omega), show below x i = below x (i-1) + x (i-1) from by
    have v := piece x (i-1) (by omega)
    rwa [show i-1+1 = i by omega] at v]
  have := nonneg g (i-1)
  omega

theorem Choice.protect (ch : Choice true x i) (h : 3 ≤ j) (a : Active x j) :
    2 ≤ i ∧ i ≤ j := by
  have z := ch.2 rfl j (by omega) a
  unfold key at z
  grind

theorem Choice.three (ch : Choice true x i) (a : Active x 3) : i = 3 := by
  have z := ch.2 rfl 3 (by decide) a
  unfold key at z
  grind

theorem Choice.low (ch : Choice true x i) (a : Active x 2) : i = 2 ∨ i = 3 := by
  have z := ch.2 rfl 2 (by decide) a
  unfold key at z
  grind

theorem step_up (x : Board) (h : 1 ≤ i) : step x i (i+1) = x (i+1)+1 := by
  simp only [step, change, single, prev]
  grind

theorem step_down (x : Board) (h : 2 ≤ i) : step x i i = x i - i := by
  simp only [step, change, single, prev]
  grind

theorem elsewhere (x : Board) (i u : Nat) (h : u ≠ i+1) : step x i u ≤ x u := by
  simp only [step, change, single, if_neg h]
  grind

theorem protects_next (v : Inv d x) (ch : Choice d x i) (h : 2 ≤ i) :
    x (i+1) < (↑i+1 : Int) := by
  apply Int.lt_of_not_ge
  intro high
  have active := ch.1.high h
  have next : Active x (i+1) := by
    rw [active_iff x (by omega), Nat.add_sub_cancel]
    omega
  have bound := v.band _ (by omega) next
  by_cases eq : i = 2
  · subst i
    rw [below_three] at bound
    cases d with
    | false => simp [extra] at bound; omega
    | true => have := ch.three next; omega
  have := prior_two v.good (i := i) (by omega)
  have := extra_bounds d
  omega

theorem cap_after (v : Inv d x) (ch : Choice d x i) : Capped (step x i) := by
  intro j hj
  by_cases eq : j = i+1
  · subst j
    rw [step_up _ (by omega)]
    have := protects_next v ch (by omega)
    omega
  · exact Int.le_trans (elsewhere _ _ _ eq) (v.cap j hj)

theorem avoids_three (v : Inv true x) (r : Represents x (denomination n)) (t : 3 ≤ x 2) :
    Active x 2 := by
  have low := v.twice
  simp [extra] at low
  have := v.good 1
  have live : 1 ≤ x 1 := by
    apply Classical.byContradiction
    intro no
    exact obstruction ⟨v.good,v.cap,v.dummy,by omega,by omega⟩ r
  rw [active_iff x (by decide)]
  exact ⟨by omega, live⟩

theorem two_after (v : Inv d x) (ch : Choice d x i) (r : Represents x (denomination n)) :
    step x i 2 ≤ 2 + extra (!d) := by
  have p := ch.1.1
  have t := v.twice
  cases d with
  | false =>
    simp [extra] at t ⊢
    by_cases one : i = 1
    · subst i
      have : step x 1 2 = x 2 + 1 := step_up x (i := 1) (by decide)
      omega
    · have := elsewhere x i 2 (by omega)
      omega
  | true =>
    simp [extra] at t ⊢
    by_cases a : Active x 2
    · have two := ch.low a
      simp only [step, change, single, prev]
      grind
    · have less : x 2 ≤ 2 := by
        apply Int.le_of_not_gt
        intro hi
        exact a (avoids_three v r (by omega))
      by_cases one : i = 1
      · subst i
        have root : 2 ≤ x 1 := ch.1.2
        rw [active_iff x (by decide)] at a
        change ¬((2 : Int) ≤ x 2 ∧ 1 ≤ x 1) at a
        have : step x 1 2 = x 2 + 1 := step_up x (i := 1) (by decide)
        omega
      · have := elsewhere x i 2 (by omega)
        omega

end NoSplit


namespace NoSplit

variable {x : Board} {i j n : Nat} {d : Bool}

theorem rise_le (x : Board) (i j : Nat) :
    below (step x i) j ≤ below x j + 1 := by
  unfold below
  rw [dot_step]
  unfold weight
  grind (splits := 15)

theorem cost_le (x : Board) (h : 2 ≤ i) (lt : i < j) :
    below (step x i) j ≤ below x j - 1 := by
  unfold below
  rw [dot_step, if_pos lt]
  have wi : weight i = 1 := if_pos h
  rw [wi, Int.mul_one]
  unfold weight
  grind

theorem old_band (v : Inv d x) (ch : Choice d x i) (hj : 3 ≤ j)
    (past : Active x j) (now : Active (step x i) j) :
    below (step x i) j ≤ (j : Int)-2+extra (!d) := by
  have prev := v.band j hj past
  cases d with
  | false =>
    have := rise_le x i j
    simp [extra] at prev ⊢
    omega
  | true =>
    obtain ⟨lo,up⟩ := ch.protect hj past
    have lt : i < j := by
      apply Nat.lt_of_not_ge
      intro nope
      have eq : i = j := by omega
      subst i
      have l := (now.high (by omega)).1
      rw [step_down _ (by omega)] at l
      have := v.cap j hj
      omega
    have := cost_le x lo lt
    simp [extra] at prev ⊢
    omega

theorem jump (v : Inv d x) (ch : Choice d x i) (hi : 3 ≤ i) (z : x (i+1) = 0) :
    below (step x i) (i+2) = below x i := by
  have atcap := (ch.1.high (by omega)).1
  have full := v.cap i hi
  unfold below
  rw [dot_step, if_pos (by omega), if_pos (by omega), if_pos (show prev i < i+2 by
      unfold prev; omega)]
  have hi' : weight (i+1) = 1 := if_pos (by omega)
  have hi'' : weight i = 1 := if_pos (by omega)
  have hp : weight (prev i) = 1 := if_pos (by unfold prev; omega)
  rw [dot, dot, z, hi', hi'', hp]
  simp only [Int.mul_one, Int.zero_mul]
  omega

theorem fresh_band (v : Inv d x) (ch : Choice d x i) (hj : 3 ≤ j)
    (past : ¬Active x j) (now : Active (step x i) j) :
    below (step x i) j ≤ (j : Int)-2+extra (!d) := by
  have cap := v.cap j hj
  have p := ch.1.1
  have old := v.twice
  have t := extra_bounds d
  have t' := extra_bounds (!d)
  have cur := now.high (by omega)
  rw [active_iff x (by omega)] at past
  by_cases top : j = i+1
  · subst j
    rw [Nat.add_sub_cancel, step_down x (by omega)] at cur
    have small : i = 2 := by
      by_cases eq : i = 2
      · exact eq
      have := v.cap i (by omega)
      omega
    subst i
    rw [below_three, step_down _ (by decide)]
    omega
  have t1 := elsewhere x i j top
  have empty : x (j-1) = 0 := by
    have := v.good (j-1)
    omega
  have raised : j = i+2 := by
    by_cases eq : j-1 = i+1
    · omega
    have := elsewhere x i (j-1) eq
    omega
  subst j
  rw [show i+2-1 = i+1 by omega] at empty
  by_cases one : i = 1
  · subst i
    rw [below_three]
    have a : step x 1 2 = x 2 + 1 := step_up x (i := 1) (by decide)
    change x 2 = 0 at empty
    omega
  by_cases two : i = 2
  · subst i
    rw [piece _ 3 (by decide), below_three, step_down _ (by decide)]
    have a : step x 2 3 = x 3 + 1 := step_up x (i := 2) (by decide)
    change x 3 = 0 at empty
    omega
  rw [jump v ch (by omega) empty]
  have := v.band i (by omega) ch.1
  omega

theorem invariant (v : Inv d x) (ch : Choice d x i) (r : Represents x (denomination n)) :
    Inv (!d) (step x i) := by
  refine ⟨step_good v.good ch.1, ?_, cap_after v ch, two_after v ch r, ?_⟩
  · have := ch.1.1
    simp only [step, change, single, v.dummy, prev]
    grind
  · intro j hj now
    by_cases past : Active x j
    · exact old_band v ch hj past now
    · exact fresh_band v ch hj past now

end NoSplit
