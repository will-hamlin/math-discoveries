import WideDefs
namespace Seven.Clock
set_option maxHeartbeats 1800000

theorem reply_wide {x y : Board} (w : wide x) (n : 0<spread x) (m : moore x y) :
    reduces (width x) y := by
  have so := m.1.1
  have cases' : (x.c=x.b ∧ x.e=x.d+2) ∨ (x.c=x.b+2 ∧ x.e=x.d) := by
    simp only [wide,spread,ordered] at w n so; omega
  have ev : (x.b+x.e+x.f)%2=0 := w.2.2.2.2.1
  have bs := w.2.2.2.1
  have za := w.1
  clear w n
  simp only [moore,drops,unit,ordered,weight] at m
  by_cases f : y.f<x.f
  · by_cases e : y.e<x.e
    · refine ⟨⟨x.a,x.b,x.c,x.d,x.e-2,x.f-2⟩,?_⟩
      simp only [wide,width,spread,moore,drops,unit,ordered,weight]
      rcases cases' with sc|sc <;> omega
    by_cases d : y.d<x.d
    · refine ⟨⟨x.a,x.b,x.c,x.d-1,x.e-1,x.f-1⟩,?_⟩
      simp only [wide,width,spread,moore,drops,unit,ordered,weight]
      rcases cases' with sc|sc <;> omega
    by_cases b : 0<x.b
    · refine ⟨⟨x.a,x.b-1,x.c-1,x.d,x.e,x.f-1⟩,?_⟩
      simp only [wide,width,spread,moore,drops,unit,ordered,weight]
      rcases cases' with sc|sc <;> omega
    by_cases c : y.c<x.c
    · refine ⟨⟨x.a,x.b,x.c-2,x.d,x.e,x.f-2⟩,?_⟩
      simp only [wide,width,spread,moore,drops,unit,ordered,weight]
      rcases cases' with sc|sc <;> omega
    · refine ⟨⟨x.a,x.b,x.c,x.d,x.e,x.f-2⟩,?_⟩
      simp only [wide,width,spread,moore,drops,unit,ordered,weight]
      rcases cases' with sc|sc <;> omega
  by_cases left : y.b<x.b ∨ y.c<x.c
  · by_cases right : y.d<x.d ∨ y.e<x.e
    · by_cases b : y.b<x.b
      · refine ⟨⟨x.a,x.b-1,x.c-1,x.d-1,x.e-1,x.f⟩,?_⟩
        simp only [wide,width,spread,moore,drops,unit,ordered,weight]
        rcases cases' with sc|sc <;> omega
      · refine ⟨⟨x.a,x.b,x.c-2,x.d-2,x.e,x.f⟩,?_⟩
        simp only [wide,width,spread,moore,drops,unit,ordered,weight]
        rcases cases' with sc|sc <;> omega
    by_cases b : y.b<x.b
    · refine ⟨⟨x.a,x.b-1,x.c-1,x.d,x.e,x.f-1⟩,?_⟩
      simp only [wide,width,spread,moore,drops,unit,ordered,weight]
      rcases cases' with sc|sc <;> omega
    · refine ⟨⟨x.a,x.b,x.c-2,x.d,x.e,x.f⟩,?_⟩
      simp only [wide,width,spread,moore,drops,unit,ordered,weight]
      rcases cases' with sc|sc <;> omega
  by_cases d : y.d<x.d
  · refine ⟨⟨x.a,x.b,x.c,x.d-1,x.e-1,x.f-1⟩,?_⟩
    simp only [wide,width,spread,moore,drops,unit,ordered,weight]
    rcases cases' with sc|sc <;> omega
  · refine ⟨⟨x.a,x.b,x.c,x.d,x.e-2,x.f⟩,?_⟩
    simp only [wide,width,spread,moore,drops,unit,ordered,weight]
    rcases cases' with sc|sc <;> omega

theorem upper_wide (x : Board) (s : ordered x) (w : wide x) :
    D x%2=0 ∧ D x≤width x := by
  induction eq : weight x using Nat.strongRecOn generalizing x with
  | ind n ih =>
    by_cases k : spread x=0
    · have p : paired x := by simp only [paired,ordered,wide,spread] at k s w ⊢; omega
      have t := sufficient x s (.inl p)
      simp only [minimal,width,weight,paired] at t p ⊢
      omega
    by_cases q : D x=0
    · omega
    obtain ⟨_,⟨y,m,rfl⟩,b⟩ := (dm x).next (by omega)
    obtain ⟨z,l,h,u⟩ := reply_wide w (by omega) m
    have i := lessMoore _ _ m
    have j := lessMoore _ _ l
    have a := ih (weight z) (by omega) z l.1.2.1 h rfl
    by_cases v : D y%2=0
    · have := (dm y).delay v _ ⟨z,l,rfl⟩; omega
    have r := (dm y).hurry (by omega) _ ⟨z,l,rfl⟩ a.1
    omega

end Seven.Clock
