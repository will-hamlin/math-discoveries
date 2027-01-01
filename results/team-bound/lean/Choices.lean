import Examples
namespace Longest.Rules
open Move

theorem choices_at_sixteen (r : Rules) (c : r.c = 2) (k : 2 ≤ r.k) :
    r.Team (club 4 2 2) (start 16) 0 ∧ ¬r.printedClaim 4 2 16 := by
  have h := r.rates
  have b : r.base = 3 := by omega
  have a : r.pay = 3 := by rw [pay,if_neg (by omega),b]
  have stop : ∀ m, ¬r.Enabled (row 1 2 1 0) m := by
    intro m e
    have t := input e
    grind
  have w₅ : r.Team (club 4 2 2) (row 1 2 1 0) 5 :=
    .done stop (by unfold club;decide)
  have w₆ : r.Team (club 4 2 2) (row 1 2 1 0) 6 :=
    .done stop (by unfold club;decide)
  have end₁ : r.Team (club 4 2 2) (row 4 1 1 0) 4 := by
    refine .take (by unfold club;decide) (split 0)
      (root (by omega) (by decide) (by decide) (by decide)) ?_
    rw [step0,b]
    exact w₅
  have end₂ : r.Team (club 4 2 2) (row 4 4 0 0) 4 := by
    refine .take (by unfold club;decide) (combine 1)
      (firstC (by omega) (by omega) (by decide)) ?_
    rw [step1,a,c]
    exact w₅
  have end₃ : r.Team (club 4 2 2) (row 7 0 1 0) 4 := by
    refine .take (by unfold club;decide) (split 0)
      (root (by omega) (by decide) (by decide) (by decide)) ?_
    rw [step0,b]
    refine .take (by unfold club;decide) (split 0)
      (root (by omega) (by decide) (by decide) (by decide)) ?_
    rw [step0,b]
    exact w₆
  have left : r.Team (club 4 2 2) (row 7 0 1 0) 3 := by
    refine .wait (by unfold club;decide)
      ⟨split 0,root (by omega) (by decide) (by decide) (by decide)⟩ ?_
    intro m e
    have := input e
    rw [show m = split 0 by grind,step0,b]
    exact end₁
  have right : r.Team (club 4 2 2) (row 7 3 0 0) 3 := by
    refine .wait (by unfold club;decide)
      ⟨split 0,root (by omega) (by decide) (by decide) (by decide)⟩ ?_
    intro m e
    have := input e
    have v : m = split 0 ∨ m = combine 1 ∨ m = split 1 := by grind
    rcases v with rfl|rfl|rfl
    · rw [step0,b];exact end₂
    · rw [step1,a,c];exact end₁
    · rw [mid_step,b,a];exact end₃
  have both : r.Team (club 4 2 2) (row 10 2 0 0) 2 := by
    refine .wait (by unfold club;decide)
      ⟨split 0,root (by omega) (by decide) (by decide) (by decide)⟩ ?_
    intro m e
    have := input e
    have v : m = split 0 ∨ m = combine 1 := by grind
    rcases v with rfl|rfl
    · rw [step0,b];exact right
    · rw [step1,a,c];exact left
  have u : r.Team (club 4 2 2) (start 16) 0 := by
    rw [team_start,compulsory_run 2 (by omega) (by decide) (by omega),b]
    exact both
  exact ⟨u,fun v => v (by omega) (by omega) (by decide) 2 (by decide) (by decide) u⟩

end Longest.Rules
