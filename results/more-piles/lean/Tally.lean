import Counts

namespace Caps
set_option maxHeartbeats 1800000

/-- Numbers selected from singletons, twos, larger odd piles and
larger even piles, respectively. -/
def Can (x : Board) (a b c d : Nat) :=
  a+U x≤O x ∧ b+V x≤E x ∧ c≤U x ∧ d≤V x

def Net (x y : Board) (a b c d : Nat) :=
  O y+a+c=O x+b+d ∧ E y+b+d=E x+c ∧ U y+c=U x+d

theorem Take.summary {x y : Board} {j : Nat} (t : Take x y j) :
    ∃ a b c d,Can x a b c d ∧ j=a+b+c+d ∧ Net x y a b c d := by
  induction t with
  | nil => exact ⟨0,0,0,0,by unfold Can; decide,rfl,by unfold Net;decide⟩
  | @skip x y j n g ih =>
    obtain ⟨a,b,c,d,h,f,u⟩ := ih
    refine ⟨a,b,c,d,?_,f,?_⟩ <;> have := cons n x <;> have := cons n y <;>
      simp only [Can,Net] at * <;> omega
  | @hit x y j n g ih =>
    obtain ⟨a,b,c,d,h,f,u⟩ := ih
    have q := cons n y
    rcases cons (n+1) x with t|t|t|t|t
    · omega
    · refine ⟨a+1,b,c,d,?_,?_,?_⟩ <;> simp only [Can,Net] at * <;> omega
    · refine ⟨a,b+1,c,d,?_,?_,?_⟩ <;> simp only [Can,Net] at * <;> omega
    · refine ⟨a,b,c+1,d,?_,?_,?_⟩ <;> simp only [Can,Net] at * <;> omega
    · refine ⟨a,b,c,d+1,?_,?_,?_⟩ <;> simp only [Can,Net] at * <;> omega

theorem realize (x : Board) (a b c d : Nat) (h : Can x a b c d) :
    ∃ y,Take x y (a+b+c+d) ∧ Net x y a b c d := by
  induction x generalizing a b c d with
  | nil =>
    have t : a=0 ∧ b=0 ∧ c=0 ∧ d=0 := by
      simp [Can,O,E,U,V,counts] at h;omega
    obtain ⟨rfl,rfl,rfl,rfl⟩ := t
    exact ⟨[],.nil,by unfold Net;decide⟩
  | cons n x ih =>
    by_cases e : Can x a b c d
    · obtain ⟨y,m,r⟩ := ih a b c d e
      refine ⟨_,.skip n m,?_⟩
      have := cons n x;have := cons n y
      unfold Net at *;omega
    cases n with
    | zero => exact False.elim (e h)
    | succ n =>
      have v := caps x
      rcases cons (n+1) x with t|t|t|t|t
      · omega
      · have g : Can x (a-1) b c d := by unfold Can at *;omega
        obtain ⟨y,m,r⟩ := ih _ _ _ _ g
        have f : a+b+c+d=(a-1)+b+c+d+1 := by unfold Can at *;omega
        rw [f]
        refine ⟨_,.hit n m,?_⟩
        have := cons n y
        simp only [Net,Can] at *
        omega
      · have g : Can x a (b-1) c d := by unfold Can at *;omega
        obtain ⟨y,m,r⟩ := ih _ _ _ _ g
        have f : a+b+c+d=a+(b-1)+c+d+1 := by unfold Can at *;omega
        rw [f]
        refine ⟨_,.hit n m,?_⟩
        have := cons n y
        simp only [Net,Can] at *
        omega
      · have g : Can x a b (c-1) d := by unfold Can at *;omega
        obtain ⟨y,m,r⟩ := ih _ _ _ _ g
        have f : a+b+c+d=a+b+(c-1)+d+1 := by unfold Can at *;omega
        rw [f]
        refine ⟨_,.hit n m,?_⟩
        have := cons n y
        simp only [Net,Can] at *
        omega
      · have g : Can x a b c (d-1) := by unfold Can at *;omega
        obtain ⟨y,m,r⟩ := ih _ _ _ _ g
        have f : a+b+c+d=a+b+c+(d-1)+1 := by unfold Can at *;omega
        rw [f]
        refine ⟨_,.hit n m,?_⟩
        have := cons n y
        simp only [Net,Can] at *
        omega

theorem build {k : Nat} (x : Board) (a b c d : Nat) (g : Can x a b c d)
    (l : 1≤a+b+c+d) (u : a+b+c+d≤k) :
    ∃ y,move k x y ∧ Net x y a b c d ∧ y.sum+(a+b+c+d)=x.sum := by
  obtain ⟨y,m,h⟩ := realize x a b c d g
  exact ⟨y,⟨_,m,l,u⟩,h,m.sum.1⟩

end Caps
