import Clock

namespace Seven.Clock
set_option maxHeartbeats 1800000

def pair (x y : Board × Nat) := exactTwo x.1 x.2 y.1 y.2
def total (x : Board × Nat) := weight x.1+x.2

theorem lessMoore (x y : Board) (m : moore x y) : weight y < weight x := by
  unfold moore at m; omega
theorem lessPair (x y : Board × Nat) (m : pair x y) : total y < total x := by
  unfold pair exactTwo at m; unfold total; omega

noncomputable def D (x : Board) := value moore weight lessMoore x
noncomputable def R (x : Board) (g : Nat) := value pair total lessPair (x,g)

theorem dm (x : Board) : Rule (fun j => ∃ y, moore x y ∧ D y=j) (D x) :=
  rule moore weight lessMoore x

theorem re (x : Board) (g : Nat) :
    Rule (fun j => ∃ y h, exactTwo x g y h ∧ R y h=j) (R x g) := by
  have e : (fun j => ∃ y, pair (x,g) y ∧ value pair total lessPair y=j) =
      (fun j => ∃ y h, exactTwo x g y h ∧ R y h=j) := by
    funext j; apply propext
    constructor
    · rintro ⟨⟨y,h⟩,m,q⟩; exact ⟨y,h,m,q⟩
    · rintro ⟨y,h,m,q⟩; exact ⟨(y,h),m,q⟩
  have t := rule pair total lessPair (x,g)
  rw [e] at t; exact t

theorem d_loss (x : Board) : loss x ↔ D x%2=0 := by
  induction eq : weight x using Nat.strongRecOn generalizing x with
  | ind n ih =>
    rw [loss]
    constructor
    · intro l
      by_cases h : D x%2=0
      · exact h
      obtain ⟨_,⟨y,m,rfl⟩,v⟩ := (dm x).next (by omega)
      exact False.elim (l y m ((ih _ (by rw [← eq]; exact lessMoore _ _ m) _ rfl).mpr (by omega)))
    · intro p y m l
      have q := (ih _ (by rw [← eq]; exact lessMoore _ _ m) _ rfl).mp l
      have := (dm x).delay p _ ⟨y,m,rfl⟩
      omega

theorem r_loss (x : Board) (g : Nat) : loss7 x g ↔ R x g%2=0 := by
  induction eq : weight x+g using Nat.strongRecOn generalizing x g with
  | ind n ih =>
    rw [loss7]
    constructor
    · intro l
      by_cases h : R x g%2=0
      · exact h
      obtain ⟨_,⟨y,k,m,rfl⟩,v⟩ := (re x g).next (by omega)
      have t : weight y+k<n := by unfold exactTwo at m; omega
      exact False.elim (l y k m ((ih _ t y k rfl).mpr (by omega)))
    · intro p y k m l
      have t : weight y+k<n := by unfold exactTwo at m; omega
      have q := (ih _ t y k rfl).mp l
      have := (re x g).delay p _ ⟨y,k,m,rfl⟩
      omega

theorem r_limit (x : Board) (g : Nat) : 2*R x g ≤ weight x+g := by
  induction eq : weight x+g using Nat.strongRecOn generalizing x g with
  | ind n ih =>
    by_cases h : R x g = 0
    · omega
    obtain ⟨_,⟨y,k,m,rfl⟩,v⟩ := (re x g).next (by omega)
    unfold exactTwo at m
    have q := ih (weight y+k) (by omega) y k rfl
    omega

theorem lower_one (x : Board) (s : ordered x) (q : x.e > 0) :
    ∃ y, moore x y ∧ y.f=x.f ∧ weight x=weight y+1 := by
  rcases (show 0<x.a ∨ x.a=0 ∧ 0<x.b ∨ x.b=0 ∧ 0<x.c ∨
      x.c=0 ∧ 0<x.d ∨ x.d=0 ∧ 0<x.e by omega) with ha|hb|hc|hd|he
  · exact ⟨{x with a:=x.a-1},by simp only [moore,drops,unit,weight,ordered] at *; repeat' first | apply And.intro | trivial | rfl | omega⟩
  · exact ⟨{x with b:=x.b-1},by simp only [moore,drops,unit,weight,ordered] at *; repeat' first | apply And.intro | trivial | rfl | omega⟩
  · exact ⟨{x with c:=x.c-1},by simp only [moore,drops,unit,weight,ordered] at *; repeat' first | apply And.intro | trivial | rfl | omega⟩
  · exact ⟨{x with d:=x.d-1},by simp only [moore,drops,unit,weight,ordered] at *; repeat' first | apply And.intro | trivial | rfl | omega⟩
  · exact ⟨{x with e:=x.e-1},by simp only [moore,drops,unit,weight,ordered] at *; repeat' first | apply And.intro | trivial | rfl | omega⟩

theorem lower (x : Board) (s : ordered x) :
    weight x + x.f ≤ 2*D x + D x%2 := by
  induction eq : weight x using Nat.strongRecOn generalizing x with
  | ind n ih =>
    have child {y} (m : moore x y) : weight y + y.f ≤ 2*D y + D y%2 :=
      ih _ (by rw [← eq]; exact lessMoore _ _ m) y m.1.2.1 rfl
    by_cases z : x.e=0
    · by_cases f : x.f=0
      · simp only [ordered,weight] at *; omega
      let y := {x with f:=x.f-1}
      have step : moore x y := by simp only [y,moore,ordered,drops,weight,unit] at *; omega
      have uniq : ∀ w, moore x w → w=y := by
        intro w m
        cases w
        simp only [y,moore,ordered,drops,weight,unit,Board.mk.injEq] at s m ⊢
        omega
      have pos : 0<D x := by
        by_cases a : D x%2=0
        · have := (dm x).delay a _ ⟨y,step,rfl⟩; omega
        omega
      obtain ⟨_,⟨w,m,rfl⟩,t⟩ := (dm x).next pos
      rw [uniq w m] at t
      have q := child step
      simp only [weight,y,ordered] at s q eq t
      omega
    by_cases e : D x%2=0
    · obtain ⟨y,m,f,u⟩ := lower_one x s (by omega)
      have q := child m
      have := (dm x).delay e _ ⟨y,m,rfl⟩
      omega
    obtain ⟨_,⟨y,m,rfl⟩,v⟩ := (dm x).next (by omega)
    have q := child m
    unfold moore drops unit at m
    omega

end Seven.Clock
