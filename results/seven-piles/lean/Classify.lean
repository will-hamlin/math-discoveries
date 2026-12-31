import Parity

namespace Seven
set_option maxHeartbeats 2000000

def typeA (y : Board) : Prop :=
  y.a=y.d ∧ y.a%2=0 ∧ y.e%2=0 ∧ y.f%2=0

/-- The input has an even subtotal on the first five heaps.
Both positions must lie in the range of the large-heap theorem. -/
def stable (y : Board) : Prop :=
  ∀ x, ordered x → reach x → reach (plus x y) → (x.a+x.b+x.c+x.d+x.e)%2=0 →
    (loss x ↔ loss (plus x y))

theorem split_loss {x : Board} (s : ordered x) (h : reach x) (l : loss x) :
    x.a%2 = (x.c-x.b)%2 ∨ (x.a=x.d ∧ x.a%2=1 ∧ x.e%2=0 ∧ x.f%2=1) := by
  by_cases n : (gaps x).a%2=1 ∧ (gaps x).c%2=1 ∧ (gaps x).e%2=1
  · left; simp only [gaps] at n; omega
  have p := (determined x s h n).mp l
  simp only [ordered,Fixed] at *
  rcases p with p|p <;> omega

theorem two_tests {y : Board} (s : ordered y) (p : stable y) :
    typeA y := by
  let x : Board := ⟨0,0,0,2,2,10+2*weight y⟩
  let z : Board := ⟨1,1,1,1,2,11+2*weight y⟩
  have sx : ordered x := by simp only [ordered,x]; omega
  have sz : ordered z := by simp only [ordered,z]; omega
  have hx : reach x := by simp only [reach,x]; omega
  have hz : reach z := by simp only [reach,z]; omega
  have px : loss x := by apply even <;> simp [x] <;> omega
  have pz : loss z := (sharp_even z sz hz (by simp [z])).mpr (by
    right; simp [z])
  have tx : ordered (plus x y) := by simp only [ordered,plus,x,weight] at s ⊢; omega
  have tz : ordered (plus z y) := by simp only [ordered,plus,z,weight] at s ⊢; omega
  have ux : reach (plus x y) := by simp only [reach,plus,x,weight]; omega
  have uz : reach (plus z y) := by simp only [reach,plus,z,weight]; omega
  have a := split_loss tx ux ((p x sx hx ux (by simp [x])).mp px)
  have b := split_loss tz uz ((p z sz hz uz (by simp [z])).mp pz)
  simp only [x,z,plus,ordered,typeA] at a b s ⊢
  omega

theorem classify {y : Board} (s : ordered y) :
    stable y ↔ typeA y := by
  refine ⟨two_tests s,?_⟩
  intro h x t hx hy sum
  have sy : ordered (plus x y) := by simp only [ordered,plus] at s t ⊢; omega
  unfold typeA at h
  unfold ordered at s
  rw [sharp_even x t hx sum, sharp_even _ sy hy (by simp only [plus]; omega)]
  simp only [Fixed,plus]
  have a : (x.a+y.a)%2=x.a%2 := by omega
  have b : (x.b+y.b)%2=x.b%2 := by omega
  have c : (x.c+y.c)%2=x.c%2 := by omega
  have d : (x.d+y.d)%2=x.d%2 := by omega
  have e : (x.e+y.e)%2=x.e%2 := by omega
  have f : (x.f+y.f)%2=x.f%2 := by omega
  have g : (x.b+y.b+(x.d+y.d))%2=(x.b+x.d)%2 := by omega
  have k : x.a+y.a=x.d+y.d ↔ x.a=x.d := by omega
  rw [a,b,c,d,e,f,g,k]

theorem slope {y : Board} (s : ordered y) (p : MooreShift y) :
    y.f ≤ 4*y.a + y.e := by
  have par := parity s p
  have eq := large_necessity y s p
  let x : Board := ⟨1,1,1,1,1,1⟩
  have sx : ordered x := by unfold ordered x; decide
  have px : loss x := (binary _ sx (by simp [x])).mpr (by simp [x,tiny])
  have tx : ordered (plus x y) := by simp only [ordered,x,plus] at s ⊢; omega
  by_cases q : y.f ≤ 4*y.a + y.e
  · exact q
  have u : reach (plus x y) := by simp only [reach,plus,x,ordered] at s ⊢; omega
  have l := split_loss tx u ((p x sx).mp px)
  simp only [plus,x,ordered] at l s
  omega

end Seven
