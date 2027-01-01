import Rows

namespace Longest.Rules
open Move
variable {r : Rules} {x y z : Int}

theorem row_root_only (z₀ : z ≤ r.c) (e : r.W (row x 0 z 0)) :
    r.base ≤ x ∧ ¬r.W (row (x-r.base) 1 z 0) := by
  cases e with
  | take m a p =>
    have b := input a
    have := r.rates
    have eq : m = split 0 := by grind
    subst m
    rw [step0] at p
    exact ⟨by grind,fun h => by have := Seat.unique h p; contradiction⟩

/-- If the direct child wins, the alternative gives a shortcut to
its only successor. If it loses, the alternative can return to it. -/
theorem extra_unit_wins (lo : r.base ≤ x) (n : 0 ≤ z) (l : z < r.c) :
    r.W (row (x-r.base) (r.c+1) z 0) := by
  have := r.rates
  by_cases q : r.W (row (x-r.pay) 0 (z+1) 0)
  · obtain ⟨units,bad⟩ := row_root_only (by omega) q
    apply to_row (firstC (by omega) (by omega) n) _ bad
    rw [step1]
    congr 1 <;> omega
  · apply to_row (midS (by omega) (by omega) n) _ q
    rw [mid_step]
    congr 1 <;> omega

theorem transfer (lo : r.pay ≤ x) (n : 0 ≤ z) (l : z < r.c) :
    r.W (row x r.c z 0) ↔ ¬r.W (row (x-r.pay) 0 (z+1) 0) := by
  have := r.rates
  have move : r.Enabled (row x r.c z 0) (combine 1) := firstC lo (Int.le_refl _) n
  have eq : r.step (row x r.c z 0) (combine 1) = row (x-r.pay) 0 (z+1) 0 := by
    rw [step1,Int.sub_self]
  refine ⟨?_,to_row move eq⟩
  intro w p
  apply refute _ w
  intro m e
  have hi := input e
  by_cases k : m = combine 1
  · subst m; rw [eq]; exact p
  have h : m = split 0 ∧ r.base ≤ x := by grind
  rw [h.1,step0]
  exact extra_unit_wins h.2 n l

theorem third_ready (lo : r.fee2 ≤ x) : r.W (row x r.c r.c 0) := by
  have := r.rates
  have m : r.Enabled (row x r.c r.c 0) (combine 2) :=
    secondC lo (Int.le_refl _) (Int.le_refl _)
  by_cases h : r.W (row (x-r.fee2) 0 0 1)
  · obtain ⟨p,child⟩ := lone h
    have main : ¬r.W (row (x-r.pay) 0 r.base 0) := by
      apply refute
      intro a e
      have v := input e
      by_cases t : a = split 2
      · subst a
        rw [top_step,Int.sub_self,show x-r.pay+r.pay-r.fee2 = x-r.fee2 by omega]
        exact h
      have q : a = split 0 ∧ r.base ≤ x-r.pay := by grind
      rw [q.1,step0]
      apply to_row (topS (by omega) (by omega) (Int.le_refl _)) _ child
      rw [top_step,Int.sub_self]
      congr 1 <;> omega
    apply to_row (firstC (by omega) (Int.le_refl _) (by omega)) _ main
    rw [step1,Int.sub_self]
    rfl
  · apply to_row m _ h
    rw [step2,Int.sub_self]

end Longest.Rules
