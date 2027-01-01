import Answer
namespace Seven.Clock
set_option maxHeartbeats 1300000

theorem tied_top (x : Board) (s : ordered x) :
    R x x.f=D x ↔ fast x := by
  rw [←at_floor x s]
  have lo := lower x s
  have hi := r_limit x x.f
  unfold L T
  constructor
  · intro h; omega
  intro h; exact uncapped _ _ s (Nat.le_refl _) (by omega)

theorem all_positive (x : Board) (s : ordered x) (h : 0<x.a) :
    loss x ∧ 2*D x=weight x+x.f ↔ x.a=1 ∧ x.d=1 ∧ x.e=2 ∧ x.f%2=1 := by
  have r := (classification x s).1
  unfold T tightRow at r
  rw [r]
  constructor
  · rintro (p|p)
    · omega
    exact p
  exact Or.inr

theorem from_three {x : Board} (h : 3≤x.a) : ¬ fast x := by
  rintro (p|⟨_,y,m,p⟩)
  · unfold tightRow at p; omega
  have v := m.1.2.2.1
  unfold unit at v
  rcases p with ⟨p,_⟩|⟨p,_⟩
  · unfold tightRow at p; omega
  rcases p with p|p|p
  · omega
  · omega
  · subst y; simp only at v; omega

theorem interior {y : Board} {t : Nat} (sy : ordered y) (st : y.f≤t) (p : Shift y t)
    (x : Board) (g : Nat) (s : ordered x) (ord : x.f≤g) (h : 3≤x.a) :
    R (plus x y) (g+t)=R x g+(weight y+t)/2 :=
  ((timing y t sy st p).2 x g s ord).2 (from_three h)

/-- A nonzero addition starting in the first pile must grow the last
pile strictly more than the penultimate one. -/
theorem top_grows {y : Board} {t : Nat} (sy : ordered y) (st : y.f≤t) (p : Shift y t)
    (a : 0<y.a) : y.f<t := by
  let x : Board := ⟨1,1,1,1,2,3⟩
  have s : ordered x := by unfold x ordered; decide
  have v := (all_positive x s (by simp [x])).mpr (by decide)
  have hi := shadow sy st p (k:=(weight y+t)/2) (by have := divisible sy st p; omega) x s
  have q := lower _ (add_ord s sy)
  have h := add_wt x y
  have f : (plus x y).f=x.f+y.f := rfl
  have l := (d_loss x).mp v.1
  have ps : 0<(plus x y).a := by simp only [plus,x]; omega
  by_cases eq : y.f=t
  · have m := (all_positive _ (add_ord s sy) ps).mp
      ⟨(d_loss _).mpr (by omega),by omega⟩
    have r := m.1
    simp only [plus,x] at r
    omega
  omega

theorem sample :
    loss ⟨1,1,1,1,2,11⟩ ∧ D ⟨1,1,1,1,2,11⟩=14 ∧
    loss ⟨1,1,2,2,3,3⟩ ∧ D ⟨1,1,2,2,3,3⟩=8 := by
  have a := ((classification ⟨1,1,1,1,2,11⟩ (by unfold ordered; decide)).1).mpr
    (by right; decide)
  have b := ((classification ⟨1,1,2,2,3,3⟩ (by unfold ordered; decide)).2.1).mpr
    (by right; right; rfl)
  refine ⟨a.1,?_,b.1,?_⟩
  · have q := a.2; change 2*D _=28 at q; omega
  · have q := b.2; change 2*D _=16 at q; omega

end Seven.Clock
