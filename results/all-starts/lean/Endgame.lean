import Target

namespace NoSplit
variable {x y : Board} {N P t : Int} {i j k b : Nat} {d : Bool}

def Endgame (x : Board) := Inv false x ∧ x 1 = 1 ∧ x 2 = 0

theorem Endgame.large (e : Endgame x) (a : Active x i) : 4 ≤ i := by
  obtain ⟨_,l,r⟩ := e
  have := a.1
  by_cases h : i = 1
  · subst i
    have low : 2 ≤ x 1 := a.2
    omega
  have c := a.high (by omega)
  by_cases h₂ : i = 2
  · subst i; omega
  by_cases h₃ : i = 3
  · subst i
    have : 1 ≤ x 2 := c.2
    omega
  omega

theorem Endgame.kept (e : Endgame x) (a : Active x i) : Endgame (step x i) := by
  have v := e.1
  have l := e.large a
  have ch : Choice false x i := ⟨a, by simp⟩
  have u : step x i 1 = 1 := (immobile x (by omega) (.inl (by omega))).trans e.2.1
  have s : step x i 2 = 0 := (immobile x (by omega) (.inl (by omega))).trans e.2.2
  refine ⟨⟨step_good v.good a,dummy_step v.dummy a,cap_after v ch,by rw [s]; decide,?_⟩,u,s⟩
  intro j hj now
  by_cases old : Active x j
  · have p := v.band j hj old
    by_cases lt : i < j
    · have := cost_le x (by omega) lt
      omega
    have non : below (step x i) j ≤ below x j := by
      unfold below
      rw [dot_step, if_neg (by omega), if_neg (by omega)]
      unfold weight
      grind
    exact Int.le_trans non p
  have s₁ := now.high (by omega)
  rw [active_iff _ (by omega)] at old
  have not_top : j ≠ i+1 := by
    intro eq
    subst j
    rw [Nat.add_sub_cancel, step_down x (by omega)] at s₁
    have := v.cap i (by omega)
    omega
  have up := elsewhere x i j not_top
  have empty : x (j-1) = 0 := by have := v.good (j-1); omega
  have above : j = i+2 := by
    by_cases eq : j-1 = i+1
    · omega
    have := elsewhere x i (j-1) eq
    omega
  subst j
  rw [show i+2-1=i+1 by omega] at empty
  rw [jump v ch (by omega) empty]
  have := v.band i (by omega) a
  omega

/-- Once the only low coin is a single unit, every play in the
controlled region has the same residual length. -/
theorem finish {x : Board} {b : Nat} {t : Int} (a : Target N P y) (v : Endgame x) (f : Budget x b)
    (r : Represents x N) (c : Account x t) (d : Bool) : Tree d x (P-t) := by
  have done : (∀ i, ¬Active x i) → Tree d x (P-t) := by
    intro h
    have term : Terminal x := ⟨h,no_high v.1.cap (by rw [v.2.2]; decide)⟩
    have eq := (a.identify v.1.good v.1.dummy term r c).2
    rw [eq, Int.sub_self]
    exact .done term
  cases b with
  | zero =>
    exact done (fun i p => Nat.lt_irrefl 0 (f.drop v.1.good p).1)
  | succ b =>
    by_cases p : ∃ i, Active x i
    · rw [show P-t = P-(t+1)+1 by omega]
      apply all_moves p (no_high v.1.cap (by rw [v.2.2]; decide))
      intro i h
      exact finish a (v.kept h) (f.drop v.1.good h).2 (r.step_rep h) (c.raise h) (!d)
    · exact done (fun i h => p ⟨i,h⟩)
termination_by b

end NoSplit



namespace NoSplit

variable {x y : Board} {N P t : Int} {i j k b : Nat} {d : Bool}

/-- A single upward chain. Only the combine immediately above the least
remaining nonunit could be ready. -/
structure Quiet (x : Board) (j : Nat) : Prop where
  low : Low x j
  fixed : ∀ i, j+1 < i → ¬Active x i
  last : Active x (j+1) → x j = 1

theorem Quiet.only (q : Quiet x j) (e : Endgame x) (a : Active x i) : i = j+1 := by
  have := e.large a
  have p := (a.high (by omega)).2
  by_cases h : j+1 < i
  · exact False.elim (q.fixed _ h a)
  by_cases lo : i ≤ j
  · have := q.low.2.2.2 (i-1) (by omega) (by omega); omega
  · omega

theorem Quiet.next (q : Quiet x j) (e : Endgame x) (a : Active x (j+1)) :
    Quiet (step x (j+1)) (j+2) := by
  have p := e.large a
  have s := e.kept a
  have up : step x (j+1) (j+2) = x (j+2)+1 := step_up _ a.1
  have low : Low (step x (j+1)) (j+2) := by
    refine ⟨by omega,s.2.1,by rw [up];have := e.1.good (j+2);omega,?_⟩
    intro i lo hi
    by_cases l : i < j
    · rw [immobile _ (by omega) (.inl (by omega))]
      exact q.low.2.2.2 _ lo l
    by_cases one : i = j
    · subst i
      have := q.last a
      simp only [step,change,single,prev]
      grind
    · rw [show i = j+1 by omega,step_down _ (by omega)]
      have := e.1.cap (j+1) (by omega)
      have := (a.high (by omega)).1
      omega
  refine ⟨low, ?_, ?_⟩
  · intro i h ac
    apply q.fixed i (by omega)
    rw [active_iff _ (by omega)]
    have old := ac.high (by omega)
    have t := elsewhere x (j+1) i (by omega)
    have w := elsewhere x (j+1) (i-1) (by omega)
    omega
  · intro ac
    have old := q.fixed (j+2+1) (by omega)
    rw [active_iff _ (by omega),Nat.add_sub_cancel] at old
    have t := elsewhere x (j+1) (j+2+1) (by omega)
    have w := (ac.high (by omega)).1
    have := e.1.good (j+2)
    omega

theorem chain_length {x : Board} {b j : Nat} {t : Int} (a : Target N P y)
    (e : Endgame x) (q : Quiet x j) (f : Budget x b) (r : Represents x N)
    (c : Account x t) :
    ∃ m : Nat, P = t + (m : Int) ∧ Low y (j+2*m) := by
  by_cases p : ∃ i, Active x i
  · obtain ⟨i,h⟩ := p
    have eq := q.only e h
    subst i
    have drop := f.drop e.1.good h
    obtain ⟨m,w,l⟩ := chain_length a (e.kept h) (q.next e h) drop.2 (r.step_rep h) (c.raise h)
    exact ⟨m+1,by omega,by rw [show j+2*(m+1) = j+2+2*m by omega]; exact l⟩
  · have done : Terminal x := ⟨fun i h => p ⟨i,h⟩,
      no_high e.1.cap (by rw [e.2.2]; decide)⟩
    obtain ⟨eq,w⟩ := a.identify e.1.good e.1.dummy done r c
    refine ⟨0,by omega,?_⟩
    simpa [← eq] using q.low
termination_by b
decreasing_by omega

end NoSplit
