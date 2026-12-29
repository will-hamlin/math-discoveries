import Glue

/-! A newly exposed isolated hidden cell is a spare. It therefore
suffices to work with the board minus isolated cells and their marks. -/
namespace Strip
set_option linter.unusedSimpArgs false

theorem robust_trap {n w e : Nat} (h : apart (near w) w) (he : sub e w) :
    Robust n ⟨w,0⟩ e := by
  induction n with
  | zero => exact robust_zero _ _
  | succ n ih =>
    apply robust_step ih
    intro m p hm hp nz ca
    obtain rfl := sub_zero hm
    simp only [push,advance,expose,near_zero,Nat.and_zero,Nat.zero_or,
      show (0 ∖ₘ 0) = 0 by decide,clean] at ca nz
    obtain ⟨i,hi⟩ := witness nz
    have ha := subset.mp (sub.trans ca (mono (diff_sub _ _))) i hi
    exact (disjoint.mp h i ha (subset.mp (hp.trans he) i hi)).elim

def isolates (x : Pos) : Nat := x.w ∖ₘ near x.w
def trimmed (x : Pos) : Pos := ⟨x.w ∖ₘ isolates x, x.b ∖ₘ near (isolates x)⟩

theorem remove_traps {x : Pos} {n e : Nat}
    (h : Robust n (trimmed x) (e ∖ₘ isolates x)) : Robust n x e := by
  let z : Pos := ⟨isolates x,0⟩
  have a : apart (near (isolates x)) x.w := noEdge (apart_diff _ _).symm
  have part : Inside z x := by
    refine ⟨diff_sub _ _,by simp [sub,z],?_⟩
    change apart (near (isolates x ||| 0)) _
    rw [Nat.or_zero]
    exact separate a (diff_sub _ _)
  apply glue part
  · exact robust_trap (separate a (diff_sub _ _)) (inter_left _ _)
  · simpa only [outside,z,Nat.zero_or,trimmed] using h

end Strip
