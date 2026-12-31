import Shape

namespace Seven
set_option maxHeartbeats 1200000

def edge (r : Row) := r.a+r.b+r.c+r.d+r.e

theorem smaller {r m : Row} (v : ok r m) : edge (sub r m) ≤ edge r := by
  simp only [edge,sub,ok] at *
  omega

theorem room {r : Row} {f : Nat} (a : 0 < r.a) (big : mass r ≤ f+3) :
    edge r + 1 ≤ f := by unfold edge; unfold mass at big; omega

theorem decrease {r m : Row} {n : Nat} (h : valid m n) (v : ok r m) :
    mass r = mass (sub r m) + n := by
  simp only [mass,sub,ok,valid] at *
  omega

theorem lower_last {r : Row} {f : Nat} (big : edge r+1 ≤ f) :
    moore (board r f) (board r (f-1)) := by
  simp only [edge,moore,board,drops,ordered,unit,weight] at *
  omega

theorem lower_row {r m : Row} {f : Nat} (big : edge r ≤ f)
    (v : ok r m) (pick : m ∈ single ∨ m ∈ double) :
    moore (board r f) (board (sub r m) f) := by
  rw [masks.1,masks.2] at pick
  simp only [edge,moore,board,drops,ordered,unit,weight,valid,ok,sub] at *
  omega

theorem lower_both {r m : Row} {f : Nat} (big : edge r+1 ≤ f)
    (v : ok r m) (pick : m ∈ single) :
    moore (board r f) (board (sub r m) (f-1)) := by
  rw [masks.1] at pick
  simp only [edge,moore,board,drops,ordered,unit,weight,valid,ok,sub] at *
  omega

theorem options {r : Row} {f : Nat} {y : Board}
    (move : moore (board r f) y) :
    y = board r (f-1) ∨
    (∃ m ∈ single, ok r m ∧ (y = board (sub r m) f ∨ y = board (sub r m) (f-1))) ∨
    (∃ m ∈ double, ok r m ∧ y = board (sub r m) f) := by
  rcases y with ⟨a,b,c,d,e,h⟩
  let m : Row := ⟨r.a-a,r.a+r.b-b,r.a+r.b+r.c-c,
    r.a+r.b+r.c+r.d-d,r.a+r.b+r.c+r.d+r.e-e⟩
  simp only [moore,board,drops,ordered,unit,weight] at move
  have v : ok r m := by simp only [ok,m]; omega
  have t : Board.mk a b c d e h = board (sub r m) h := by
    simp only [board,sub,m,Board.mk.injEq]
    repeat' first | apply And.intro | trivial | rfl | omega
  by_cases k : m.a+m.b+m.c+m.d+m.e = 0
  · left
    simp only [board,Board.mk.injEq,m] at k ⊢
    omega
  right
  by_cases s : m.a+m.b+m.c+m.d+m.e = 1
  · left
    refine ⟨m,masks.1.mpr ?_,v,?_⟩
    · simp only [valid,m] at s ⊢; omega
    rcases (show h=f ∨ h=f-1 by omega) with rfl|rfl
    · exact .inl t
    · exact .inr t
  right
  refine ⟨m,masks.2.mpr ?_,v,?_⟩
  · simp only [valid,m] at k s ⊢; omega
  have h' : h=f := by simp only [m] at k s; omega
  subst h
  exact t

end Seven
