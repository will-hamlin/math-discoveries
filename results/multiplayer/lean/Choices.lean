import Queue
namespace Longest.Rules
open Move
variable {r : Rules} {p i j x y z : Int}

theorem sleeping (g : 3 ≤ p) (q : z ≤ r.c) (u : r.Force p (row x 0 z 0) i)
    (v : i ≠ p-1) : r.base ≤ x := by
  have h := r.rates
  by_cases l : r.base ≤ x
  · exact l
  have a : r.Force p (row x 0 z 0) (p-1) := by
    apply Force.done
    intro m e
    have := input e
    grind
  exact False.elim (v (Force.unique g u a))

theorem waking (g : 3 ≤ p) (q : z ≤ r.c) (u : r.Force p (row x 0 z 0) 0) :
    r.base ≤ x ∧ r.Force p (row (x-r.base) 1 z 0) (p-1) := by
  have h := r.rates
  obtain ⟨m,e,w⟩ := Force.opening g u
  have := input e
  have eq : m = split 0 := by grind
  subst m
  rw [step0] at w
  exact ⟨by grind,w⟩

theorem mover_direct (g : 3 ≤ p) (l : r.pay ≤ x) (q : 0 ≤ z) (k : z < r.c)
    (u : r.Force p (row x r.c z 0) 0) :
    r.Force p (row (x-r.pay) 0 (z+1) 0) (p-1) := by
  have h := r.rates
  obtain ⟨m,e,w⟩ := Force.opening g u
  have := input e
  by_cases a : m = combine 1
  · rwa [a,(direct l q).2] at w
  have d : m = split 0 ∧ r.base ≤ x := by grind
  rw [d.1,step0] at w
  have v : r.Force p (row (x-r.pay) 0 (z+1) 0) (p-1-1) := by
    apply w.after (by omega) (midS (by omega) (by omega) q)
    rw [mid_step]; congr 1 <;> omega
  have enough := sleeping g (by omega) v (by omega)
  have v₁ := v.after (by omega) (root enough (by decide) (by omega) (by decide))
    (step0 _ _ _ _ _)
  have v₂ : r.Force p (row (x-r.pay-r.base) 1 (z+1) 0) (p-1-1) := by
    apply w.after (by omega) (firstC (by omega) (by omega) q)
    rw [step1]; congr 1 <;> omega
  have := Force.unique g v₁ v₂
  omega

theorem two_choices (g : 3 ≤ p) (l : r.pay ≤ x) (q : 0 ≤ z) (k : z < r.c) :
    r.Force p (row x r.c z 0) i ↔
      (i=0 ∧ r.Force p (row (x-r.pay) 0 (z+1) 0) (p-1)) ∨
      (i=1 ∧ r.Force p (row (x-r.pay) 0 (z+1) 0) 0) := by
  have h := r.rates
  obtain ⟨e,eq⟩ := direct l q
  constructor
  · intro u
    have v := u.index g
    by_cases a : i = 0
    · subst i; exact Or.inl ⟨rfl,mover_direct g l q k u⟩
    have t := u.after a e eq
    have enough := sleeping g (by omega) t (by omega)
    have f := fork_limit g u (by omega) q
    have b : i = 1 := by omega
    exact Or.inr ⟨b,by rwa [show i-1 = 0 by omega] at t⟩
  · rintro (⟨rfl,u⟩|⟨rfl,u⟩)
    · exact Force.play e eq u
    · obtain ⟨en,w⟩ := waking g (by omega) u
      apply Force.wait (by decide) (by omega) ⟨_,e⟩
      intro m k₁
      have := input k₁
      by_cases a : m = combine 1
      · rw [a,eq];exact u
      have d : m = split 0 := by grind
      rw [d,step0]
      apply Force.play (firstC (by omega) (by omega) q) _ w
      rw [step1]; congr 1 <;> omega

end Longest.Rules
