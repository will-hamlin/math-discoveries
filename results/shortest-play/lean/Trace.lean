import Reduction
import Project
namespace Seven.Clock

set_option maxHeartbeats 1900000

theorem add_ord {x y : Board} (sx : ordered x) (sy : ordered y) : ordered (plus x y) := by
  simp only [ordered,plus] at *
  omega

theorem add_wt (x y : Board) : weight (plus x y) = weight x + weight y := by
  simp only [weight,plus]; omega

def floorD (x : Board) := (weight x+x.f)/2

/-- Check the parity of every odd-total board with the given six-pile prefix. -/
theorem lens {y : Board} {t k : Nat} (sy : ordered y) (st : y.f≤t)
    (p : Shift y t) (u : weight y+t=2*k) (x : Board) (s : ordered x)
    (h : Nat) (lo : floorD x ≤ h) :
    min (D x) h % 2 = min (D (plus x y)) (h+k) % 2 := by
  let g := 2*h+1-weight x
  unfold floorD at lo
  have ord : x.f≤g := by unfold g; omega
  have v : weight x+g=2*h+1 := by unfold g; omega
  have w : weight (plus x y)+(g+t)=2*(h+k)+1 := by rw [add_wt]; omega
  have big : (plus x y).f ≤ g+t := by simp only [plus]; omega
  have a := p x g s ord
  rw [r_loss,r_loss,odd x g s ord (by omega),odd _ _ (add_ord s sy) big (by omega)] at a
  omega

theorem parity_k {y : Board} {t k : Nat} (sy : ordered y) (st : y.f≤t)
    (p : Shift y t) (u : weight y+t=2*k) : k%2=0 := by
  let x : Board := ⟨0,0,0,0,2,2⟩
  have sx : ordered x := by unfold ordered x; decide
  have val : D x%2=0 := (d_loss x).mp (by apply even <;> decide)
  have h := lower x sx
  have lo : 4 ≤ D x := by
    change 4+2 ≤ _ at h
    omega
  have a := lens sy st p u x sx 3 (by unfold floorD weight x; decide)
  have b := lens sy st p u x sx 4 (by unfold floorD weight x; decide)
  omega

theorem double {y : Board} {t : Nat} (sy : ordered y) (st : y.f≤t) (p : Shift y t) :
    Shift (plus y y) (t+t) := by
  intro x g s h
  have eq : plus (plus x y) y=plus x (plus y y) := by simp [plus,Nat.add_assoc]
  have m := (p x g s h).trans (p _ _ (add_ord s sy) (by simp only [plus]; omega))
  rwa [eq,Nat.add_assoc] at m

theorem divisible {y : Board} {t : Nat} (sy : ordered y) (st : y.f≤t) (p : Shift y t) :
    (weight y+t)%4=0 := by
  have a := parity_k (add_ord sy sy) (by change y.f+y.f≤t+t; omega) (double sy st p)
    (k:=weight y+t) (by rw [add_wt]; omega)
  have b := parity_k sy st p (k:=(weight y+t)/2) (by omega)
  omega

/-- The first place where the alternating sequence has a repeat determines
the untruncated remoteness unless it lies at or below the available range. -/
theorem recover {a b k l : Nat} (evenk : k%2=0)
    (same : ∀ h, l≤h → min a h%2 = min b (h+k)%2) (r : l≤a) :
    b ≤ a+k ∧ a%2=b%2 ∧ (l<a → b=a+k) := by
  have high := same (l+a+b) (by omega)
  have top : a%2=b%2 := by
    rw [Nat.min_eq_left (by omega),Nat.min_eq_left (by omega)] at high
    exact high
  have t := same (a+1) (by omega)
  have bound : b≤a+k := by omega
  refine ⟨bound,top,?_⟩
  intro strict
  have w := same (a-1) (by omega)
  omega

theorem shadow {y : Board} {t k : Nat} (sy : ordered y) (st : y.f≤t)
    (p : Shift y t) (u : weight y+t=2*k) (x : Board) (s : ordered x) :
    D (plus x y) ≤ D x+k ∧ D x%2=D (plus x y)%2 ∧
    (floorD x<D x → D (plus x y)=D x+k) := by
  apply recover (parity_k sy st p u) (lens sy st p u x s)
  have := lower x s
  unfold floorD
  omega

end Seven.Clock
