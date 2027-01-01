import Switch

namespace NoSplit
variable {x y : Board} {N P t : Int} {i j k b : Nat}

theorem Switch.alternate (s : Switch x) : Active x 1 ∧
    step x 1 1 = 0 ∧ step x 1 2 = 3 ∧ divide (step x 1) 2 = step x 2 := by
  obtain ⟨l,r⟩ := s
  refine ⟨⟨by decide,show (2 : Int) ≤ x 1 by omega⟩,?_,?_,?_⟩
  · simp [step,change,single,prev,l]
  · simp [step,change,single,prev,r]
  · funext u
    change x u + change 1 u + change 2 u - change 1 u = x u + change 2 u
    omega

theorem Switch.slots (s : Switch x) (c : Choice true x 2)
    (h : Active (step x 1) i) : 4 ≤ i ∧ Active (step x 2) i := by
  obtain ⟨_,l,r,_⟩ := s.alternate
  have a := h.1
  by_cases k : i = 1
  · subst i; have root : 2 ≤ step x 1 1 := h.2; omega
  have p := h.high (by omega)
  by_cases z : i = 2
  · subst i; have t : 1 ≤ step x 1 1 := p.2; omega
  by_cases t : i = 3
  · subst i
    have := elsewhere x 1 3 (by decide)
    have a := s.2
    have e : Active x 3 := (active_iff x (by decide)).mpr
      ⟨by omega, show 1 ≤ x 2 by omega⟩
    have := c.three e
    omega
  have hi : 4 ≤ i := by omega
  refine ⟨hi,(active_iff _ (by omega)).mpr ⟨?_,?_⟩⟩
  · have := elsewhere x 1 i (by omega)
    rw [immobile x (by decide) (.inr (by omega))]
    omega
  · have := elsewhere x 1 (i-1) (by omega)
    simp only [step, change, single, prev]
    grind

theorem wait_commute (x : Board) (i : Nat) :
    divide (step (step x 1) i) 2 = step (step x 2) i := by
  funext u
  change x u + change 1 u + change i u + change 2 u - change 1 u =
    x u + change 2 u + change i u
  omega

/-- Insert exactly one split. The opponent can cover it immediately or
delay by one higher combine. Either way play returns to the endgame. -/
theorem take_extra (s : Switch x) (v : Inv true x) (ch : Choice true x 2)
    (a : Target N P y) (f : Budget x b) (r : Represents x N) (c : Account x t) :
    Tree true x (P-t+1) := by
  obtain ⟨one,l,h,restore⟩ := s.alternate
  have e := s.endgame v ch
  have budget := (f.drop v.good ch.1).2
  have value := r.step_rep ch.1
  have bill := c.raise ch.1
  have wait : Split (step x 1) 2 := ⟨by decide, by omega⟩
  apply Tree.choose (.join 1 one)
  rw [show P-t = P-(t+1)+1 by omega]
  apply Tree.cover ⟨_,.split 2 wait⟩
  intro z hz
  cases hz with
  | split j p =>
    have eq : j=2 := by
      obtain ⟨g,w⟩ := p
      by_cases eq : j=2
      · exact eq
      have := v.cap j (by omega)
      have := elsewhere x 1 j (by omega)
      omega
    subst j
    rw [restore]
    exact finish a e budget value bill true
  | join i ac =>
    obtain ⟨lo,act⟩ := s.slots ch ac
    have ready : Split (step (step x 1) i) 2 := by
      refine ⟨by decide, ?_⟩
      rw [immobile _ (by omega) (.inl (by omega))]
      omega
    rw [show P-(t+1) = P-(t+1+1)+1 by omega]
    apply Tree.choose (.split 2 ready)
    rw [wait_commute]
    exact finish a (e.kept act) (budget.drop e.1.good act).2 (value.step_rep act)
      (bill.raise act) false

end NoSplit
