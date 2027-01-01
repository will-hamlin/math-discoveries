import Choices
namespace Longest.Rules
open Move
variable {r : Rules} {p i j x y z : Int}

/-- The downstream two exits cannot both be wins for their own movers. -/
theorem clash (g : 3 ≤ p)
    (u : r.Force p (row (x-r.fee2) 0 0 1) 0)
    (v : r.Force p (row (x-r.pay) 0 r.base 0) 0) : False := by
  have h := r.rates
  obtain ⟨m,e,w⟩ := Force.opening g u
  have t := input e
  have a : m = split 0 := by grind
  rw [a,step0] at w
  obtain ⟨n,d,b⟩ := Force.opening g v
  have s := input d
  by_cases l : n = split 2
  · rw [l,top_step,Int.sub_self,show x-r.pay+r.pay-r.fee2 = x-r.fee2 by omega] at b
    have := Force.unique g u b
    omega
  have j : n = split 0 ∧ r.base ≤ x-r.pay := by grind
  rw [j.1,step0] at b
  have f := b.after (by omega) (topS (by omega) (by decide) (Int.le_refl _))
    (top_step _ _ _ _)
  rw [Int.sub_self,show x-r.pay-r.base+r.pay-r.fee2 = x-r.fee2-r.base by omega] at f
  have := Force.unique g w f
  omega

theorem only_pivot (g : 3 ≤ p) (l : r.fee2 ≤ x)
    (u : r.Force p (row x r.c r.c 0) i) : i = 0 := by
  have h := r.rates
  have ind := u.index g
  by_cases a : i = 0
  · exact a
  have v := u.after a (secondC l (Int.le_refl _) (Int.le_refl _)) (step2 _ _ _ _)
  rw [Int.sub_self] at v
  have en : r.base ≤ x-r.fee2 := by
    by_cases e : r.base ≤ x-r.fee2
    · exact e
    have b : r.Force p (row (x-r.fee2) 0 0 1) (p-1) := by
      apply Force.done
      intro m d
      have := input d
      grind
    have := Force.unique g v b
    omega
  have f := fork_limit g u (by omega) (by omega)
  obtain ⟨e,eq⟩ := direct (r := r) (x := x) (z := r.c) (by omega) (by omega)
  have w := u.after a e eq
  rw [show i-1=0 by omega] at w v
  rw [show r.c+1=r.base by omega] at w
  exact False.elim (clash g v w)

end Longest.Rules
