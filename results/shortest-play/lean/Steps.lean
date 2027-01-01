import TwoShort
namespace Seven.Clock
set_option maxHeartbeats 1600000

theorem btarget {x y : Board} (s : stagger x) (m : moore x y)
    (h : (y.b<x.b ∧ (y.a<x.a ∨ y.e<x.e)) ∨
      (y.f<x.f ∧ (y.a<x.a ∨ y.e<x.e))) : reply x y := by
  simp only [stagger,moore,drops,unit,weight,ordered] at s m
  refine ⟨⟨x.a-1,x.b-1,x.c,x.d,x.e-1,x.f-1⟩,?_,.inl ⟨?_,?_⟩⟩ <;>
    simp only [wide,spread,width,moore,drops,unit,weight,ordered] <;> omega

theorem ctarget {x y : Board} (s : stagger x) (m : moore x y)
    (h : (y.d<x.d ∧ (y.a<x.a ∨ y.c<x.c ∨ y.f<x.f)) ∨
      (y.c<x.c ∧ y.f<x.f)) : reply x y := by
  simp only [stagger,moore,drops,unit,weight,ordered] at s m
  refine ⟨⟨x.a-1,x.b,x.c-1,x.d-1,x.e,x.f-1⟩,?_,.inl ⟨?_,?_⟩⟩ <;>
    simp only [wide,spread,width,moore,drops,unit,weight,ordered] <;> omega

theorem dtarget {x y : Board} (s : stagger x) (m : moore x y)
    (h : 1<x.b) (k : y.a=x.a ∧ y.d=x.d ∧ y.e=x.e) : reply x y := by
  simp only [stagger,moore,drops,unit,weight,ordered] at s m
  refine ⟨⟨x.a,x.b-1,x.c-1,x.d,x.e,x.f-1⟩,?_,.inr (.inr ⟨.inl ?_,?_⟩)⟩ <;>
    simp only [stagger,moore,drops,unit,weight,ordered] <;> omega

theorem etarget {x y : Board} (s : stagger x) (m : moore x y)
    (h : x.c<x.d) (k : y.a=x.a ∧ y.b=x.b ∧ y.c=x.c) : reply x y := by
  simp only [stagger,moore,drops,unit,weight,ordered] at s m
  refine ⟨⟨x.a,x.b,x.c,x.d-1,x.e-1,x.f-1⟩,?_,.inr (.inr ⟨.inl ?_,?_⟩)⟩ <;>
    simp only [stagger,moore,drops,unit,weight,ordered] <;> omega

theorem stagger_reply {x y : Board} (a : stagger x) (l : moore x y) : reply x y := by
  have s := a
  have m := l
  simp only [stagger,moore,drops,unit,weight,ordered] at s m
  by_cases b : y.b<x.b
  · by_cases j : y.a<x.a ∨ y.e<x.e
    · exact btarget a l (.inl ⟨b,j⟩)
    by_cases d : y.d<x.d
    · refine ⟨⟨x.a,x.b-1,x.c-1,x.d-1,x.e-1,x.f⟩,?_,.inr (.inr ⟨.inl ?_,?_⟩)⟩ <;>
        simp only [stagger,moore,drops,unit,weight,ordered] <;> omega
    exact dtarget a l (by omega) (by omega)
  by_cases d : y.d<x.d
  · by_cases j : y.a<x.a ∨ y.c<x.c ∨ y.f<x.f
    · exact ctarget a l (.inl ⟨d,j⟩)
    exact etarget a l (by omega) (by omega)
  by_cases f : y.f<x.f
  · by_cases j : y.a<x.a ∨ y.e<x.e
    · exact btarget a l (.inr ⟨f,j⟩)
    by_cases q : y.c<x.c
    · exact ctarget a l (.inr ⟨q,f⟩)
    by_cases bb : 1<x.b
    · exact dtarget a l bb (by omega)
    by_cases dd : x.c<x.d
    · exact etarget a l dd (by omega)
    have lower : x.f=5 ∨ 7≤x.f := by omega
    refine ⟨⟨1,1,2,2,3,x.f-2⟩,?_,.inr (.inr ⟨?_,?_⟩)⟩
    · simp only [moore,drops,unit,weight,ordered]; omega
    · rcases lower with l|l
      · right; right; unfold nugget; simp [l]
      · left; simp [stagger]; omega
    · simp only [weight]; omega
  · refine ⟨⟨x.a-1,x.b,x.c-1,x.d,x.e-1,x.f⟩,?_,.inl ⟨?_,?_⟩⟩ <;>
      simp only [wide,spread,width,moore,drops,unit,weight,ordered] <;> omega

end Seven.Clock
