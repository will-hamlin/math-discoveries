import Verify

/-! The two short boards. Indices are zero-based. On one column we pair
the two cells at each end. On two columns we complete the end row or
pair the middle two rows in the same column. -/
namespace Strip

theorem opening_valid (n x r : Nat) : (opening n x r).Valid := by
  apply disjoint.mpr
  intro j
  simp only [opening,hand,hdiff,hor]
  grind

theorem lift_loss {x : Pos} (hx : x.Valid) (h : Lift x.size 0 x 0) : ¬Wins x := by
  apply robust_loss hx
  simpa only [cap_zero,pad_zero,shift,Nat.shiftLeft_zero] using h 0 0

private def trivialCat := Catalog.leaf ⟨⟨0,0⟩,0,0⟩
private theorem trivial_all (n : Nat) : trivialCat.all n := lift_inert _ _ _

private theorem short_table {x : Pos} (h : x.Valid) (m : Nat) (p : Plan)
    (hm : m ≠ 0 ∧ sub m x.b) (hp : check trivialCat 0 (play x m) 0 p = true) :
    Wins x := by
  apply wins_reply h (m := m) hm
  apply lift_loss (play_valid h m)
  suffices g : ∀ n, Lift n 0 (play x m) 0 from g _
  intro n
  induction n with
  | zero => exact fun _ _ => robust_zero _ _
  | succ n ih => exact lift_step ih (check_ok (trivial_all n) hp)

private theorem short_traps {x : Pos} (h : x.Valid) (m : Nat)
    (hm : m ≠ 0 ∧ sub m x.b) (hp : reduce trivialCat 0 (play x m) 0 (.trim .stop) = true) :
    Wins x :=
  wins_reply h (m := m) hm (lift_loss (play_valid h m) (reduction (trivial_all _) hp))

private def skipTurn := Plan.result 0 .stop
private def lastTwo (i r : Nat) := Plan.test i skipTurn (.result r .stop)
private def trap (r : Nat) := Plan.result r (.trim .stop)
private def top := Plan.test 1 (.test 6 skipTurn (trap 130)) (.test 6 (trap 68) (trap 4))
private def bottom := Plan.test 2 (.test 7 skipTurn (trap 68)) (.test 7 (trap 130) (trap 2))

theorem one_column : ¬FirstWins 1 := by
  rintro ⟨x,hx,r,hr,h⟩
  obtain rfl : x = 0 := by omega
  apply h
  rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 by omega) with rfl|rfl|rfl|rfl
  · exact short_table (opening_valid _ _ _) 2 (lastTwo 2 8) (by decide) (by decide)
  · exact short_table (opening_valid _ _ _) 1 (lastTwo 2 8) (by decide) (by decide)
  · exact short_table (opening_valid _ _ _) 8 (lastTwo 1 1) (by decide) (by decide)
  · exact short_table (opening_valid _ _ _) 4 (lastTwo 1 1) (by decide) (by decide)

theorem two_columns : ¬FirstWins 2 := by
  rintro ⟨x,hx,r,hr,h⟩
  apply h
  rcases (show x = 0 ∨ x = 1 by omega) with rfl|rfl <;>
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 by omega) with rfl|rfl|rfl|rfl
  · exact short_table (opening_valid _ _ _) 32 top (by decide) (by decide)
  · exact short_traps (opening_valid _ _ _) 4 (by decide) (by decide)
  · exact short_traps (opening_valid _ _ _) 2 (by decide) (by decide)
  · exact short_table (opening_valid _ _ _) 256 bottom (by decide) (by decide)
  · exact short_table (opening_valid _ _ _) 1 top (by decide) (by decide)
  · exact short_traps (opening_valid _ _ _) 128 (by decide) (by decide)
  · exact short_traps (opening_valid _ _ _) 64 (by decide) (by decide)
  · exact short_table (opening_valid _ _ _) 8 bottom (by decide) (by decide)

end Strip
