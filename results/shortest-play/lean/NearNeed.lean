import First
namespace Seven.Clock
set_option maxHeartbeats 1100000

theorem from_zero {y z : Board} (b : back y z) (a : y.a=0) :
    y.c≤y.b+1 ∧ y.e≤y.d+1 ∧ weight y+y.f≤4*y.f+2 := by
  obtain ⟨m,p⟩ := b
  have f := m.1.2.2.2.2.2.2.2
  have t : z.a=0 := by have := m.1.2.2.1; unfold unit at this; omega
  have u : paired z ∧ weight y+y.f=weight z+z.f+2 := by
    rcases p with ⟨(p|p),q⟩|⟨(p|p|p),q⟩
    · exact ⟨p,q⟩
    · unfold special at p; omega
    · unfold stagger at p; omega
    · unfold triple at p; omega
    · unfold nugget at p; subst z; exact False.elim ((by decide : (1:Nat)≠0) t)
  simp only [weight,paired,moore,ordered,drops,unit] at m u ⊢
  omega

theorem flat {x : Board} (s : ordered x) (p : almost x) (one : x.a=1)
    (c : x.b=x.c) (e : x.d=x.e) (lo : weight x+x.f≤4*x.f+3) :
    triple x := by
  have avoid : ∀ y, moore x y → ¬ loss y := by
    have l := (d_loss _).mpr p.1; rwa [loss] at l
  simp only [ordered,almost,weight,triple] at s p lo ⊢
  by_cases h : x.e=x.f
  · omega
  let row : Row := ⟨x.b,0,x.d-x.b,0,x.f-1-x.d⟩
  exfalso
  apply avoid (Five.face row)
  · simp only [moore,drops,unit,weight,ordered,Five.face,row]; omega
  rw [Five.correct]
  simp [Five.label,row]; omega

theorem middle {x y z : Board} (one : x.a=1) (s : ordered x)
    (c : x.c=x.b+1) (e : x.e=x.d+1) (lim : x.f=x.b+x.d)
    (bb : 1<x.b) (h : y={x with b:=x.b-1}) (b : back y z) : False := by
  subst y
  obtain ⟨m,p⟩ := b
  simp only [moore,drops,unit,ordered,weight] at m s p
  rcases p with ⟨(p|p),q⟩|⟨(p|p|p),q⟩
  · unfold paired at p; omega
  · unfold special at p; omega
  · unfold stagger at p; omega
  · unfold triple at p; omega
  · unfold nugget at p; subst z; simp only at m q; omega

theorem upper {x y z : Board} (one : x.a=1) (_s : ordered x)
    (c : x.c=x.b+1) (e : x.e=x.d+1) (lim : x.f=x.b+x.d)
    (bb : x.b=1) (d : 2<x.d) (h : y={x with d:=x.d-1}) (b : back y z) :
    x.d=3 := by
  subst y
  obtain ⟨m,p⟩ := b
  simp only [moore,drops,unit,ordered,weight] at m _s p
  rcases p with ⟨(p|p),q⟩|⟨(p|p|p),q⟩
  · unfold paired at p; omega
  · unfold special at p; omega
  · unfold stagger at p; omega
  · unfold triple at p; omega
  · unfold nugget at p; subst z; simp only at m q; omega

theorem last_case {x : Board} (s : ordered x) (p : almost x) (res : restoration x)
    (a : x.a=1) (c : x.c=x.b+1) (e : x.e=x.d+1) (t : x.f=x.b+x.d) :
    nugget x := by
  have b : x.b=1 := by
    by_cases b : x.b=1
    · exact b
    have hi : 1<x.b := by unfold ordered at s; omega
    obtain ⟨z,u⟩ := res {x with b:=x.b-1}
      (by simp only [ordered,moore,drops,unit,weight] at s ⊢; omega)
      (by simp only [weight]; omega) rfl
    exact False.elim (middle a s c e t hi rfl u)
  by_cases hi : 2<x.d
  · obtain ⟨z,u⟩ := res {x with d:=x.d-1}
      (by simp only [ordered,moore,drops,unit,weight] at s ⊢; omega)
      (by simp only [weight]; omega) rfl
    have v := upper a s c e t b hi rfl u
    have l := (d_loss x).mpr p.1
    rw [loss] at l
    exact False.elim (l _ (show moore x ⟨1,1,1,2,4,4⟩ from by
      simp only [moore,ordered,drops,unit,weight] at s ⊢; omega) special_four)
  cases x
  simp only [ordered,nugget,Board.mk.injEq] at s a b c e t hi ⊢
  omega

theorem near_necessary (x : Board) (s : ordered x) (p : almost x) : oddShape x := by
  induction eq : weight x using Nat.strongRecOn generalizing x with
  | ind n ih =>
    have res := almost_restore p (fun z h u v => ih (weight z) (by omega) z u v rfl)
    have a := least_pile x s p res
    let y : Board := {x with a:=0}
    obtain ⟨z,b⟩ := res y (by simp only [ordered,y,moore,drops,unit,weight] at s ⊢; omega)
      (by simp only [weight,y]; omega) rfl
    have t := from_zero b rfl
    have q : (x.b=x.c ∧ x.d=x.e) ∨
        (x.c=x.b+1 ∧ x.e=x.d+1 ∧ (x.b+x.d+x.f)%2=0 ∧ x.b+x.d≤x.f) := by
      simp only [y,ordered,weight,almost] at s p t
      omega
    rcases q with q|q
    · right; left
      exact flat s p a q.1 q.2 (by simp only [y,weight] at t ⊢; omega)
    by_cases j : x.f=x.b+x.d
    · exact .inr (.inr (last_case s p res a q.1 q.2.1 j))
    left; unfold stagger; omega

end Seven.Clock
