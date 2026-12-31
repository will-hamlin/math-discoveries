import Binary

namespace Seven
set_option maxHeartbeats 1400000

theorem moore_suffix {y : Board} (s : ordered y) (p : MooreShift y) (z : y.a=0) : y.f=0 := by
  have q := large_necessity y s p
  let x : Board := ⟨1,1,1,1,1,1⟩
  let w := plus (plus x y) y
  have sx : ordered x := by unfold ordered x; decide
  have px : loss x := (binary x sx (by decide)).mpr (by simp [tiny,x])
  have pw : loss w := (twice s p x sx).mp px
  unfold ordered at s
  have sw : ordered w := by simp only [ordered,w,plus,x]; omega
  have test := (binary w sw (by simp only [w,plus,x]; omega)).mp pw
  simp only [tiny,w,plus,x] at test
  omega

/-- A three-pile obstruction to a positive addition to the seventh pile alone. -/
theorem small_exact : loss7 ⟨0,0,0,0,1,2⟩ 2 := by
  have terminal : loss7 ⟨0,0,0,0,0,0⟩ 1 := by
    rw [loss7]
    intro y h m
    simp only [exactTwo,weight] at m
    omega
  rw [loss7]
  intro y h move p
  rw [loss7] at p
  apply p _ _ _ terminal
  simp only [exactTwo,drops,ordered,weight,unit] at move ⊢
  omega

theorem suffix {y : Board} {t : Nat} (s : ordered y) (_h : y.f ≤ t) (p : Shift y t)
    (zero : y.a=0) : t=0 := by
  have eq := moore_suffix s (projected p) zero
  have x : ordered ⟨0,0,0,0,1,2⟩ := by unfold ordered; decide
  have z := (p _ 2 x (by decide)).mp small_exact
  have id : plus ⟨0,0,0,0,1,2⟩ y = ⟨0,0,0,0,1,2⟩ := by
    simp only [ordered,plus,Board.mk.injEq] at s ⊢
    omega
  rw [id] at z
  apply Classical.byContradiction
  intro a
  have q := (projection _ _ (show weight ⟨0,0,0,0,1,2⟩ ≤ 2+t by change 3 ≤ 2+t; omega)).mp z
  have v := (binary _ x (by decide)).mp q
  simp [tiny] at v

theorem dichotomy {y : Board} {t : Nat} (s : ordered y) (h : y.f ≤ t) (p : Shift y t) :
    t=0 ∨ (0 < y.a ∧ y.a=y.b ∧ y.b=y.c ∧ y.c=y.d) := by
  have main := necessary y t s h p
  by_cases u : y.a=0
  · exact .inl (suffix s h p u)
  unfold ordered at s
  omega

end Seven
