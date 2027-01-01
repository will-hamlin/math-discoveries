import NearCore
namespace Seven.Clock
set_option maxHeartbeats 1800000

theorem least_pile (x : Board) (s : ordered x) (p : almost x) (r : restoration x) : x.a=1 := by
  have pos := nozero s p
  by_cases i : x.a=1
  · exact i
  have test (y : Board) (m : moore x y) (w : weight x=weight y+1) (f : x.f=y.f)
      (high : 2≤y.a) : y.c=y.b+1 ∧ y.e=y.d+1 := by
    obtain ⟨z,b⟩ := r y m w f
    exact (large_back b high).2
  have left : x.b<x.c → x.c=x.b+2 ∧ x.e=x.d+1 := by
    intro h
    have q := test {x with c:=x.c-1} (by simp only [moore,drops,unit,ordered,weight] at s ⊢; omega)
      (by simp only [weight]; omega) rfl (by simp only; omega)
    simp only at q; omega
  have right : x.d<x.e → x.c=x.b+1 ∧ x.e=x.d+2 := by
    intro h
    have q := test {x with e:=x.e-1} (by simp only [moore,drops,unit,ordered,weight] at s ⊢; omega)
      (by simp only [weight]; omega) rfl (by simp only; omega)
    simp only at q; omega
  have tie : x.b=x.c ∧ x.d=x.e := by
    unfold ordered at s
    by_cases u : x.b<x.c
    · have l := left u; have q := right (by omega); omega
    by_cases v : x.d<x.e
    · have q := right v; omega
    omega
  by_cases j : x.a<x.b
  · have q := test {x with b:=x.b-1} (by simp only [moore,drops,unit,ordered,weight] at s ⊢; omega)
      (by simp only [weight]; omega) rfl (by simp only; omega)
    simp only at q; omega
  by_cases k : x.c<x.d
  · have q := test {x with d:=x.d-1} (by simp only [moore,drops,unit,ordered,weight] at s ⊢; omega)
      (by simp only [weight]; omega) rfl (by simp only; omega)
    simp only at q; omega
  have t : 3≤x.a := by simp only [almost,weight,ordered] at p s; omega
  have q := test {x with a:=x.a-1} (by simp only [moore,drops,unit,ordered,weight] at s ⊢; omega)
    (by simp only [weight]; omega) rfl (by simp only; omega)
  simp only at q; omega

theorem special_four : loss ⟨1,1,1,2,4,4⟩ := by
  have a : loss ⟨0,0,0,2,4,4⟩ := by apply even <;> decide
  have b : loss ⟨0,1,1,1,3,4⟩ := (Five.correct ⟨1,0,0,2,1⟩).mpr (by decide)
  have c : loss ⟨0,1,1,2,2,3⟩ := (Five.correct ⟨1,0,1,0,1⟩).mpr (by decide)
  rw [loss]
  intro y m h
  have alt : moore y ⟨0,0,0,2,4,4⟩ ∨ moore y ⟨0,1,1,1,3,4⟩ ∨ moore y ⟨0,1,1,2,2,3⟩ := by
    by_cases i : y.b=0
    · left; simp only [ordered,moore,drops,unit,weight] at m ⊢; omega
    by_cases j : y.f=3
    · right; right; simp only [ordered,moore,drops,unit,weight] at m ⊢; omega
    right; left; simp only [ordered,moore,drops,unit,weight] at m ⊢; omega
  rw [loss] at h
  rcases alt with m|m|m
  · exact h _ m a
  · exact h _ m b
  · exact h _ m c

end Seven.Clock
