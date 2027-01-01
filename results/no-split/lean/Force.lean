import Caps


namespace NoSplit

def Budget (x : Board) (b : Nat) := ∀ n, dot (fun _ => 1) x n ≤ (b : Int)

variable {x : Board} {i j n k b : Nat} {d : Bool}

theorem budget_start (n : Int) (pos : 0 ≤ n) : Budget (start n) n.toNat := by
  intro k
  change dot _ (single 1 n) k ≤ _
  rw [dot_single]
  split <;> simp <;> omega

theorem Budget.drop (f : Budget x b) (g : Good x) (a : Active x i) :
    0 < b ∧ Budget (step x i) (b-1) := by
  have p := step_good g a
  have desc : ∀ n, dot (fun _ => 1) (step x i) n < (b : Int) := by
    intro n
    let t := n+i+2
    have inc : n ≤ t := by unfold t; omega
    have mon : dot (fun _ => 1) (step x i) n ≤ dot (fun _ => 1) (step x i) t := by
      clear_value t
      induction inc with
      | refl => exact Int.le_refl _
      | @step j _ ih =>
        rw [dot, Int.mul_one]
        have := p j
        omega
    have large : i+1 < t := by unfold t; omega
    have pre : prev i < t := by unfold prev; omega
    rw [dot_step _ _ _ t, if_pos large, if_pos (by omega), if_pos pre, Int.mul_one] at mon
    have := f t
    have := a.1
    omega
  have g0 := desc 0
  rw [dot] at g0
  refine ⟨by omega, fun n => ?_⟩
  have := desc n
  omega

theorem pick_large {i : Nat} (a : Active x i) (h : 2 ≤ i) :
    ∃ j, Choice true x j := by
  by_cases earlier : ∃ j, 2 ≤ j ∧ Active x j ∧ key j < key i
  · obtain ⟨j, hj, active, lt⟩ := earlier
    exact pick_large active hj
  · exact ⟨i, a, fun _ j hj act => ⟨h, Nat.le_of_not_lt
      (fun lt => earlier ⟨j, hj, act, lt⟩)⟩⟩
termination_by key i

theorem choice_exists (d : Bool) (a : Active x i) : ∃ j, Choice d x j := by
  by_cases high : ∃ j, 2 ≤ j ∧ Active x j
  · obtain ⟨j, hj, act⟩ := high
    obtain ⟨l,c,h⟩ := pick_large act hj
    exact ⟨l,c,fun _ => h rfl⟩
  · exact ⟨i,a, fun _ j hj act => False.elim (high ⟨j, hj, act⟩)⟩

theorem choice_unique (a : Choice true x i) (c : Choice true x j) : i = j := by
  have l := a.1.1
  have t := c.1.1
  by_cases hi : 2 ≤ i
  · obtain ⟨hj,lt⟩ := c.2 rfl i hi a.1
    have le := (a.2 rfl j hj c.1).2
    unfold key at le lt
    grind
  · by_cases hj : 2 ≤ j
    · have := (a.2 rfl j hj c.1).1
      omega
    · omega

def Terminal (x : Board) := (∀ i, ¬Active x i) ∧ ∀ j, ¬Split x j

/-- A finite strategy tree. At an opponent node all legal moves are
    combines and every one is explored. At a policy node the unique
    priority combine is used, even if a split is also available.
    Leaves have no available moves of either type. -/
inductive Forces : Bool → Board → Prop where
  | done {turn : Bool} {y : Board} (endgame : Terminal y) : Forces turn y
  | play {turn : Bool} {y : Board}
      (blocked : turn = false → ∀ j, ¬Split y j)
      (exists_move : ∃ i, Choice turn y i)
      (continue_all : ∀ i, Choice turn y i → Forces (!turn) (step y i)) :
      Forces turn y

theorem no_split (v : Inv d x) (r : Represents x (denomination n))
    (h : d = false ∨ ∀ i, ¬Active x i) : ∀ j, ¬Split x j := by
  rintro j ⟨hj,high⟩
  by_cases z : j = 2
  · subst j
    have t := v.twice
    rcases h with e | e
    · subst d
      simp [extra] at t
      omega
    · cases d with
      | true => exact e 2 (avoids_three v r (by omega))
      | false => simp [extra] at t; omega
  · have := v.cap j (by omega)
    omega

theorem force (v : Inv d x) (r : Represents x (denomination n)) (f : Budget x b) :
    Forces d x := by
  induction b generalizing d x with
  | zero =>
    have endgame : ∀ i, ¬Active x i :=
      fun _ a => Nat.lt_irrefl 0 (f.drop v.good a).1
    exact .done ⟨endgame, no_split v r (.inr endgame)⟩
  | succ b ih =>
    by_cases next : ∃ i, Active x i
    · obtain ⟨i,a⟩ := next
      refine .play (fun e => no_split v r (.inl e)) (choice_exists d a) (fun j h => ?_)
      exact ih (invariant v h r) (r.step_rep h.1) (f.drop v.good h.1).2
    · have endgame : ∀ i, ¬Active x i := fun i a => next ⟨i,a⟩
      exact .done ⟨endgame, no_split v r (.inr endgame)⟩

theorem initial (d : Bool) (n : Nat) : Inv d (start (denomination n)) := by
  have := positive n
  have := extra_bounds d
  constructor
  · intro u; unfold start; split <;> omega
  · simp [start]
  · intro u hu
    simp [start, show u ≠ 1 by omega]
  · simp only [start]; split <;> omega
  · intro j hj a
    have t := (a.high (by omega)).1
    rw [start, if_neg (by omega)] at t
    omega

/-- Published Conjecture 6.7, numbered 7.7 in the preprint. -/
theorem conjecture_6_7 (n : Nat) (d : Bool) : Forces d (start (denomination n)) := by
  have := positive n
  exact force (initial d n) (start_rep _) (budget_start _ (by omega))

end NoSplit
