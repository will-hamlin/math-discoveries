import ForceCore
namespace Seven.Clock
set_option maxHeartbeats 1300000

def answer (x y : Board) : Prop :=
  ∃ z, moore y z ∧ paired z ∧ weight z+z.f+4=weight x+x.f

theorem respond {x y : Board} (h : shape x) (m : moore x y) : answer x y := by
  rcases h with p|p
  · by_cases z : x.d=0
    · refine ⟨⟨0,0,0,0,0,x.f-2⟩,?_⟩
      simp only [paired,moore,drops,unit,weight,ordered] at m p ⊢
      repeat' first | apply And.intro | trivial | rfl | omega
    by_cases cross : y.b<x.b ∧ y.d<x.d
    · refine ⟨⟨0,x.b-1,x.b-1,x.d-1,x.d-1,x.f⟩,?_⟩
      simp only [paired,moore,drops,unit,weight,ordered] at m p ⊢
      repeat' first | apply And.intro | trivial | rfl | omega
    by_cases first : y.b<x.b ∨ x.b=x.d
    · refine ⟨⟨0,x.b-1,x.b-1,x.d,x.d,x.f-1⟩,?_⟩
      simp only [paired,moore,drops,unit,weight,ordered] at m p ⊢
      repeat' first | apply And.intro | trivial | rfl | omega
    · refine ⟨⟨0,x.b,x.b,x.d-1,x.d-1,x.f-1⟩,?_⟩
      simp only [paired,moore,drops,unit,weight,ordered] at m p ⊢
      repeat' first | apply And.intro | trivial | rfl | omega
  · by_cases both : y.b=0
    · refine ⟨⟨0,0,0,1,1,x.f⟩,?_⟩
      simp only [special,paired,moore,drops,unit,weight,ordered] at m p ⊢
      repeat' first | apply And.intro | trivial | rfl | omega
    · refine ⟨⟨0,1,1,1,1,x.f-1⟩,?_⟩
      simp only [special,paired,moore,drops,unit,weight,ordered] at m p ⊢
      repeat' first | apply And.intro | trivial | rfl | omega

theorem sufficient (x : Board) (s : ordered x) (h : shape x) : minimal x := by
  induction eq : weight x using Nat.strongRecOn generalizing x with
  | ind n ih =>
    have reply {y : Board} (m : moore x y) :
        D y%2=1 ∧ 2*D y+2≤weight x+x.f := by
      obtain ⟨z,q,p,u⟩ := respond h m
      have e := lessMoore _ _ m
      have f := lessMoore _ _ q
      have a := ih _ (by omega) z q.1.2.1 (.inl p) rfl
      by_cases v : D y%2=0
      · have w := (dm y).delay v _ ⟨z,q,rfl⟩; have b := a.1; omega
      have r := (dm y).hurry (by omega) _ ⟨z,q,rfl⟩ a.1
      unfold minimal at a
      omega
    have lim := lower x s
    by_cases z : D x=0
    · unfold minimal; omega
    obtain ⟨_,⟨y,m,rfl⟩,b⟩ := (dm x).next (by omega)
    have t := reply m
    unfold minimal
    omega

end Seven.Clock
