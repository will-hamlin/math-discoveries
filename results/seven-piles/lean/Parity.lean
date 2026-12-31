import Suffix

namespace Seven

theorem parity {y : Board} (s : ordered y) (p : MooreShift y) :
    y.a%2=0 ∧ y.e%2=0 ∧ y.f%2=0 := by
  have eq := large_necessity y s p
  let x : Board := ⟨0,0,0,2,2,10+2*weight y⟩
  let w := plus x y
  have sx : ordered x := by simp only [ordered,x]; omega
  have px : loss x := by apply even <;> simp [x] <;> omega
  have pw : loss w := (p x sx).mp px
  have sw : ordered w := by simp only [ordered,w,plus,x] at s ⊢; omega
  have hw : Large w := by simp only [Large,w,plus,x,weight]; omega
  have th := (by_row sw hw).mp pw
  have rep : (gaps w).c=0 := by simp only [ordered,gaps,w,plus,x] at s ⊢; omega
  have diff : (gaps w).d=2 := by simp only [ordered,gaps,w,plus,x] at s ⊢; omega
  have u : (gaps w).a%2=0 ∧ (gaps w).e%2=0 ∧ w.f%2=0 := by
    by_cases v : (gaps w).a%2=0 ∧ (gaps w).e%2=0
    · simp [wants,tag,rep,diff,v.1,v.2] at th
      exact ⟨v.1,v.2,th⟩
    · have n : tag (gaps w)=0 := by simp [tag,rep,diff,v]
      exact False.elim (none n _ th)
  simp only [ordered,gaps,w,plus,x] at u s
  omega

theorem necessary_form {y : Board} {t : Nat} (s : ordered y) (h : y.f ≤ t)
    (p : Shift y t) :
    t=0 ∨ ∃ r u v : Nat, 0 < r ∧ r ≤ u ∧ u ≤ v ∧
      y = ⟨2*r,2*r,2*r,2*r,2*u,2*v⟩ := by
  have par := parity s (projected p)
  rcases dichotomy s h p with z|nonzero
  · exact .inl z
  right
  refine ⟨y.a/2,y.e/2,y.f/2,?_⟩
  cases y
  simp only [ordered,Board.mk.injEq] at *
  omega

end Seven
