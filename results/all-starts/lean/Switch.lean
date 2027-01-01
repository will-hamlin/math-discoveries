import Endgame

namespace NoSplit
variable {x y : Board} {N P t : Int} {i j k b : Nat} {d : Bool}

theorem unit_cap (v : Inv d x) (ch : Choice d x i) (safe : x 2 = 3 → 1 ≤ x 1) :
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
        rw [active_iff _ (by decide)] at a
        exact a ⟨by omega, safe (by omega)⟩
      by_cases one : i = 1
      · subst i
        have root : 2 ≤ x 1 := ch.1.2
        rw [active_iff x (by decide)] at a
        change ¬((2 : Int) ≤ x 2 ∧ 1 ≤ x 1) at a
        have : step x 1 2 = x 2 + 1 := step_up x (i := 1) (by decide)
        omega
      · have := elsewhere x i 2 (by omega)
        omega

theorem regular (v : Inv d x) (ch : Choice d x i) (safe : x 2 = 3 → 1 ≤ x 1) :
    Inv (!d) (step x i) := by
  refine ⟨step_good v.good ch.1, ?_, cap_after v ch, unit_cap v ch safe, ?_⟩
  · have := ch.1.1
    simp only [step, change, single, v.dummy, prev]
    grind
  · intro j hj now
    by_cases past : Active x j
    · exact old_band v ch hj past now
    · exact fresh_band v ch hj past now


theorem relax (v : Inv false x) : Inv true x := by
  refine ⟨v.good,v.dummy,v.cap,?_,?_⟩
  · have := v.twice
    simp [extra] at this ⊢
    omega
  · intro j p u
    have := v.band j p u
    simp [extra] at this ⊢
    omega

def Switch (x : Board) := x 1 = 2 ∧ x 2 = 2
def Clear (x : Board) := ∀ j, 3 ≤ j → ¬Active x j

theorem Switch.ready (s : Switch x) : Active x 2 := by
  rw [active_iff _ (by decide)]
  unfold Switch at s
  rw [show 2-1=1 by decide]
  exact ⟨by omega,by omega⟩

theorem Switch.endgame (s : Switch x) (v : Inv true x) (c : Choice true x 2) :
    Endgame (step x 2) := by
  obtain ⟨l,r⟩ := s
  refine ⟨regular v c (by omega),?_,?_⟩ <;> simp [step,change,single,prev,l,r]

theorem Switch.chain (s : Switch x) (g : Good x) (q : Clear x) :
    Quiet (step x 2) 3 := by
  obtain ⟨l,r⟩ := s
  have nn := g 3
  have up : step x 2 3 = x 3+1 := step_up _ (by decide)
  refine ⟨⟨by decide,by simp [step,change,single,prev,l],?_,?_⟩,?_,?_⟩
  · omega
  · intro i h u; rw [show i = 2 by omega]; simp [step,change,single,prev,r]
  · intro i h a
    have t := a.high (by omega)
    have := elsewhere x 2 i (by omega)
    have := elsewhere x 2 (i-1) (by omega)
    exact q i (by omega) ((active_iff _ (by omega)).mpr ⟨by omega,by omega⟩)
  · intro a
    have no := q 4 (by decide)
    rw [active_iff _ (by decide),show 4-1 = 3 by decide] at no
    have t := a.high (by omega)
    have p := elsewhere x 2 (3+1) (by omega)
    simp only [Nat.reduceAdd,Nat.reduceSub] at t p
    omega

end NoSplit


namespace NoSplit

variable {x y : Board} {N P t u : Int} {i j k b : Nat}

theorem Switch.never (s : Switch x) (q : Clear x) (v : Inv false x)
    (a : Target N P y) (f : Budget x b) (r : Represents x N) (c : Account x t)
    (bns : Bonus y u) (even : (P-t+u)%2 = 0) : False := by
  have p := s.ready
  have ch : Choice true x 2 := by
    refine ⟨p, fun _ j hj e => ?_⟩
    have eq : j = 2 := by
      apply Classical.byContradiction
      intro ne
      exact q j (by omega) e
    subst j
    exact ⟨by decide,Nat.le_refl _⟩
  have e := s.endgame (relax v) ch
  obtain ⟨m, len, l⟩ := chain_length a e (s.chain v.good q)
    (f.drop v.good p).2 (r.step_rep p) (c.raise p)
  obtain ⟨low,hi,iff⟩ := bns
  by_cases one : u = 1
  · obtain ⟨j,jl,jm⟩ := iff.mp one
    have := jl.unique l
    omega
  · have exc : Exception y := ⟨_,l,by omega⟩
    exact one (iff.mpr exc)

/-- On a reply turn, a switch board must have come from joining two
units under the prescribed priority rule. No higher combine is live. -/
theorem after_clear (v : Inv true x) (c : Choice true x i)
    (s : Switch (step x i)) : Clear (step x i) := by
  obtain ⟨first,second⟩ := s
  have pos := c.1.1
  have t := v.twice
  simp [extra] at t
  have one : i = 1 := by
    by_cases h : i = 1
    · exact h
    have l := elsewhere x i 1 (by omega)
    have m := elsewhere x i 2 (by omega)
    have av : Active x 2 := (active_iff _ (by decide)).mpr ⟨by omega,
      show 1 ≤ x 1 by omega⟩
    rcases c.low av with rfl | rfl
    · rw [step_down _ (by decide)] at second; omega
    · have z := v.band 3 (by decide) c.1
      rw [below_three] at z
      simp [extra] at z
      have cut : step x 3 2 = x 2-1 := by simp [step,change,single,prev]; omega
      omega
  subst i
  have low : step x 1 2 = x 2+1 := step_up _ (by decide)
  intro j h a
  have u := a.high (by omega)
  have p := elsewhere x 1 j (by omega)
  have w : 1 ≤ x (j-1) := by
    by_cases z : j=3
    · subst j; change 1 ≤ x 2; omega
    have := elsewhere x 1 (j-1) (by omega)
    omega
  have := (c.2 rfl j (by omega) ((active_iff _ (by omega)).mpr ⟨by omega,w⟩)).1
  omega

end NoSplit
