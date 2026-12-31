import Truth

namespace Seven

set_option maxHeartbeats 1100000

def gaps (x : Board) : Row :=
  ⟨x.a,x.b-x.a,x.c-x.b,x.d-x.c,x.e-x.d⟩

def reach (x : Board) : Prop := x.a+x.b+x.c+x.d+x.e ≤ x.f+3

theorem enough {x : Board} (h : Large x) : reach x := by
  unfold Large at h
  unfold reach
  omega

theorem sharp {x : Board} (s : ordered x) (h : reach x) :
    loss x ↔ wants (gaps x) x.f := by
  have e : board (gaps x) x.f = x := by
    cases x
    simp only [board,gaps,ordered,Board.mk.injEq] at *
    repeat' first | apply And.intro | trivial | rfl | omega
  have m : mass (gaps x) ≤ x.f+3 := by
    simp only [mass,gaps,reach,ordered] at *
    omega
  exact (iff_of_eq (congrArg loss e.symm)).trans (formula _ _ m (by
    simp only [ordered,edge,gaps] at s ⊢; omega))

theorem by_row {x : Board} (s : ordered x) (h : Large x) :
    loss x ↔ wants (gaps x) x.f := sharp s (enough h)

theorem determined (x : Board) (order : ordered x) (big : reach x)
    (never : ¬ ((gaps x).a%2=1 ∧ (gaps x).c%2=1 ∧ (gaps x).e%2=1)) :
    loss x ↔ Fixed x := by
  rw [sharp order big]
  unfold wants
  have top : tag (gaps x) ≤ 2 := by
    unfold tag
    split <;> (try split) <;> (try split) <;> omega
  have h : tag (gaps x) ≠ 3 := by omega
  have q : tag (gaps x) ≠ 4 := by omega
  simp only [h,q,false_and,or_false]
  unfold ordered at order
  generalize hv : tag (gaps x) = u
  unfold tag at hv
  split at hv <;> (try split at hv) <;> (try split at hv) <;>
    simp only [Fixed,gaps] at * <;> omega

theorem sharp_even (x : Board) (order : ordered x) (big : reach x)
    (sum : (x.a+x.b+x.c+x.d+x.e)%2=0) : loss x ↔ Fixed x := by
  apply determined x order big
  unfold ordered at order
  simp only [gaps]
  omega

theorem even_case : EvenCase :=
  fun x s h => sharp_even x s (enough h)

theorem seven_even {x : Board} {g : Nat} (order : ordered x)
    (big : reach x) (huge : weight x ≤ g) (sum : (x.a+x.b+x.c+x.d+x.e)%2=0) :
    loss7 x g ↔ Fixed x :=
  (projection x g huge).trans (sharp_even x order big sum)

theorem twice {y : Board} (s : ordered y) (p : MooreShift y)
    (x : Board) (sx : ordered x) : loss x ↔ loss (plus (plus x y) y) := by
  have m : ordered (plus x y) := by simp only [ordered,plus] at *; omega
  exact (p x sx).trans (p _ m)

theorem large_necessity (y : Board) (s : ordered y) (p : MooreShift y) :
    y.a = y.d := by
  let f := 11+2*weight y
  let x : Board := ⟨1,1,1,1,2,f⟩
  let w := plus (plus x y) y
  have sx : ordered x := by simp only [ordered,x,f]; omega
  have hx : Large x := by simp only [Large,x,f]; omega
  have px : loss x := (even_case x sx hx (by simp only [x])).mpr (by
    right; refine ⟨by change 1%2=1; decide,rfl,by change 2%2=0; decide,?_⟩; simp only [x,f]; omega)
  have sw : ordered w := by simp only [ordered,w,plus,x,f,weight] at s ⊢; omega
  have hw : Large w := by simp only [Large,w,plus,x,f,weight]; omega
  have pw : loss w := (twice s p x sx).mp px
  have test := (even_case w sw hw (by simp only [w,plus,x]; omega)).mp pw
  simp only [Fixed,w,plus,x] at test
  omega

theorem necessary : FirstFour := by
  exact fun y _ s _ p => large_necessity y s (projected p)

end Seven
