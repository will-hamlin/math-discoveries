import Reduction

/-! Classify every position with a gap, including all positions reached
from an opening on a ring. A position outside the label either has a
winning move that shortens the gap or can be filled to a maximal pair. -/
namespace Rings
open Rooms Classical
noncomputable section

variable {n m d : Nat} {E : Graph n} {z : Route n} {s t : State n m}

theorem stable (h : Fits z d s) (k : Fits z d t) (g : Move E s t)
    (l : Label z d s) (w : Label z d t) : False := by
  have u := grows g.2
  have e := l.2.2 _ w.2.1 (u.tips_le z d)
  exact g.1 (l.1.fixed h k u e)

theorem fill_move (hm : 0 < m) (a : Arc E z d) (h : Fits z d s)
    (v : eligible d (tips z d s)) (hn : ¬Label z d s) :
    ∃ t, Move E s t ∧ Fits z d t ∧ Label z d t := by
  obtain ⟨q,w,l⟩ := above (F := Candidate d (Same z d)) (p := tips z d s)
    ⟨v,tips_agree z d s⟩
  have k := pack_fits hm (eligible_valid w.1.1) z d
  have eq := pack_tips a w.1.2
  have ht : Label z d (pack z d q) := ⟨pack_solid _ _ _,by rwa [eq]⟩
  exact ⟨_,⟨fun e => hn (e.symm ▸ ht),(same_gap a h k).mpr (pack_mono h l)⟩,k,ht⟩

theorem solve_gap {s : State n m} (hm : 0 < m) (a : Arc E z d) (h : Fits z d s)
    (ih : SolvedBelow E m d) : Losing E s ↔ Label z d s := by
  rw [Losing]
  have k := reduction hm a h ih
  constructor
  · intro win
    apply Classical.byContradiction
    intro hn
    have v : eligible d (tips z d s) := by
      apply k.mpr
      rintro ⟨t,g,_,l⟩
      exact win t g l
    obtain ⟨t,g,f,l⟩ := fill_move hm a h v hn
    exact win t g ((solve_gap hm a f ih).mpr l)
  · intro l t g ht
    by_cases f : Fits z d t
    · exact stable h f g l ((solve_gap hm a f ih).mp ht)
    · exact k.mp l.2.1.1 ⟨t,g,f,ht⟩
termination_by remaining s
decreasing_by all_goals exact g.decrease

theorem solution (hm : 0 < m) (a : Arc E z d) (h : Fits z d s) :
    Losing E s ↔ Label z d s := by
  induction d using Nat.strongRecOn generalizing z s with
  | ind d ih =>
    exact solve_gap hm a h (fun lt ar f => ih _ lt ar f)

/-- Preserve the route description on all moves. -/
theorem next_gap (a : Arc E z d) (h : Fits z d s) (g : Grow E s t) :
    ∃ e y, e ≤ d ∧ Arc E y e ∧ Fits y e t := by
  by_cases k : Fits z d t
  · exact ⟨d,z,Nat.le_refl _,a,k⟩
  cases d with
  | zero =>
    exfalso
    apply k
    intro v
    have none : ¬Hole z 0 v := by rintro ⟨i,hi,hd,_⟩; omega
    exact iff_of_false ((grows g).active (fun e => none ((h v).mp e))) none
  | succ d =>
    cases d with
    | zero =>
      refine ⟨0,z,by omega,⟨?_,?_⟩,?_⟩
      · intro i j hi hd; omega
      · intro i hi hd; omega
      · intro v
        exact iff_of_false (one_entered h g k v) (by rintro ⟨i,hi,hd,_⟩; omega)
    | succ d =>
      obtain ⟨i,j,c,f⟩ := has_cut a h g (by omega) k
      exact ⟨_,_,Nat.le_of_lt c.small,c.arc a,f⟩

def Recognized (E : Graph n) (s : State n m) :=
  ∃ d z, Arc E z d ∧ Fits z d s ∧ Label z d s

theorem recognize (hm : 0 < m) (a : Arc E z d) (h : Fits z d s) :
    Losing E s ↔ Recognized E s := by
  constructor
  · exact fun l => ⟨d,z,a,h,(solution hm a h).mp l⟩
  · rintro ⟨_,_,ar,f,l⟩
    exact (solution hm ar f).mpr l

theorem strategy (hm : 0 < m) (a : Arc E z d) (h : Fits z d s) :
    ¬Losing E s ↔ ∃ t, Move E s t ∧ Recognized E t := by
  constructor
  · intro hn
    apply Classical.byContradiction
    intro he
    apply hn
    rw [Losing]
    intro t g l
    obtain ⟨_,_,_,ar,f⟩ := next_gap a h g.2
    exact he ⟨_,g,(recognize hm ar f).mp l⟩
  · rintro ⟨t,g,_,_,ar,f,l⟩ hs
    rw [Losing] at hs
    exact hs t g ((solution hm ar f).mpr l)

end
end Rings
