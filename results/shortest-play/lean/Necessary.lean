import Candidates
import Five

namespace Seven.Clock
set_option maxHeartbeats 1800000

theorem eliminate {x : Board} (s : ordered x) (p : minimal x) (u : weight x≤3*x.f)
    (h : alternatives x) : shape x := by
  have avoid : ∀ y, moore x y → ¬ loss y := by
    have a := (d_loss _).mpr p.1
    rwa [loss] at a
  simp only [ordered,alternatives,minimal,weight] at s h p u
  rcases h with h|h|h|h|h|h
  · left; unfold paired; omega
  · right; unfold special; omega
  · exfalso
    apply avoid {x with f:=x.f-1}
    · simp only [moore,drops,unit,ordered,weight]
      omega
    apply even <;> simp only <;> omega
  · exfalso
    apply avoid ⟨0,0,0,0,2,x.f⟩
    · simp only [moore,drops,unit,ordered,weight]; omega
    apply even <;> simp <;> omega
  · exfalso
    apply avoid ⟨0,0,2,2,2,x.f⟩
    · simp only [moore,drops,unit,ordered,weight]; omega
    apply even <;> simp <;> omega
  · exfalso
    let row : Row := ⟨1,0,0,2,x.f-3⟩
    apply avoid (Five.face row)
    · simp only [Five.face,row,moore,drops,unit,ordered,weight]; omega
    rw [Five.correct]
    simp [Five.label,row]
    omega

theorem necessary_shape (x : Board) (s : ordered x) (p : minimal x) : shape x := by
  induction eq : weight x using Nat.strongRecOn generalizing x with
  | ind n ih =>
    have test (y : Board) (m : moore x y) (w : weight x=weight y+1) (f : x.f=y.f) :
        near y ∧ weight x≤3*x.f := by
      obtain ⟨z,v,k,l,g⟩ := restore p m w f
      have t := ih (weight z) (by omega) z v.1.2.1 g rfl
      obtain ⟨a,_⟩ := near_of v k l t
      refine ⟨a,?_⟩
      have : weight z≤3*z.f := by
        have b := v.1.2.1
        simp only [weight,ordered,shape,paired,special] at b t ⊢
        omega
      omega
    have bound : weight x≤3*x.f := by
      by_cases h : x.e=0
      · simp only [ordered,weight] at s ⊢; omega
      obtain ⟨y,m,e,w⟩ := lower_one x s (by omega)
      exact (test y m w e.symm).2
    apply eliminate s p bound
    apply shortlist s
    · unfold tests
      refine ⟨?_,?_,?_,?_,?_⟩
      · intro hx
        apply (test {x with a:=x.a-1} ?_ ?_ rfl).1 <;>
          simp only [ordered,moore,drops,unit,weight] at s ⊢ <;> omega
      · intro hx
        apply (test {x with b:=x.b-1} ?_ ?_ rfl).1 <;>
          simp only [ordered,moore,drops,unit,weight] at s ⊢ <;> omega
      · intro hx
        apply (test {x with c:=x.c-1} ?_ ?_ rfl).1 <;>
          simp only [ordered,moore,drops,unit,weight] at s ⊢ <;> omega
      · intro hx
        apply (test {x with d:=x.d-1} ?_ ?_ rfl).1 <;>
          simp only [ordered,moore,drops,unit,weight] at s ⊢ <;> omega
      · intro hx
        apply (test {x with e:=x.e-1} ?_ ?_ rfl).1 <;>
          simp only [ordered,moore,drops,unit,weight] at s ⊢ <;> omega
    · unfold minimal at p
      omega

end Seven.Clock
