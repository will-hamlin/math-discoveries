import Edges

/-! One parent array suffices to construct all possible rootings. -/
namespace Rooms.Rooting
open Classical
noncomputable section
variable {n : Nat} {E : Graph n} {r v : Fin n}
variable (T : Rooting E r)

def turn (h : E v r) : Rooting E v where
  parent := fun u => if u = v ∨ u = r then v else T.parent u
  height := fun u => if u = v then T.height r + 1 else T.height u
  fixed := by simp
  rises := by
    intro u hu
    rw [if_neg hu]
    by_cases he : u = r
    · rw [if_pos (Or.inr he),if_pos rfl,he]
      omega
    · rw [if_neg (not_or_intro hu he)]
      have hl := T.rises u he
      split
      next heq =>
        have hne : v ≠ r := by
          intro hv
          exact T.no_loop r (hv ▸ h)
        have hv := T.rises v hne
        rw [T.parent_of_neighbor h] at hv
        rw [heq] at hl
        omega
      · exact hl
  links := by
    intro a b
    have e := T.parent_of_neighbor h
    have d := T.fixed
    have hne : v ≠ r := by
      intro hv
      exact T.no_loop r (hv ▸ h)
    rw [T.links]
    grind

def above (v : Fin n) := number (fun w => T.height v < T.height w)

theorem above_parent (h : v ≠ r) : T.above (T.parent v) < T.above v := by
  have hp := T.rises v h
  apply number_strict (fun w hw => Nat.lt_trans hp hw)
  intro he
  have := congrFun he (T.parent v)
  exact Nat.lt_irrefl _ (Eq.mpr this hp)

def reroot (v : Fin n) : Rooting E v :=
  if h : v = r then h.symm ▸ T
  else (reroot (T.parent v)).turn (T.parent_edge h)
termination_by T.above v
decreasing_by exact T.above_parent h

def allRoots : Roots E := fun v => T.reroot v

end
end Rooms.Rooting
