import Std

/- The post-opening game. Bit 8*r + c means row r, column c is occupied.
   A square can only use a neighbour on the board *before* the move. -/
namespace LinkStones

abbrev Board := BitVec 64
abbrev Square := Fin 64

def neighbours (i j : Square) : Prop :=
  let r := i.val / 8
  let c := i.val % 8
  let u := j.val / 8
  let v := j.val % 8
  (r = u ∧ (c + 1 = v ∨ v + 1 = c)) ∨
  (c = v ∧ (r + 1 = u ∨ u + 1 = r))

def Move (s t : Board) : Prop :=
  s ≠ t ∧ s &&& t = s ∧
  ∀ i : Square, t.getLsbD i.val = true → s.getLsbD i.val = false →
    ∃ j : Square, s.getLsbD j.val = true ∧ neighbours i j

theorem grows {s t : Board} (h : Move s t) : s.toNat < t.toNat := by
  have e := congrArg BitVec.toNat h.2.1
  rw [BitVec.toNat_and] at e
  have le : s.toNat ≤ t.toNat := e ▸ (Nat.and_le_right (n := s.toNat) (m := t.toNat))
  exact Nat.lt_of_le_of_ne le (fun h' => h.1 (BitVec.eq_of_toNat_eq h'))

/-- The side to move wins exactly when it can leave a losing position.
    Thus the player to move on the full board loses. -/
def Wins (s : Board) : Prop :=
  ∃ t : Board, ∃ _ : Move s t, ¬ Wins t
termination_by 2^64 - s.toNat
decreasing_by
  have := grows (by assumption : Move s t)
  have := t.isLt
  omega

end LinkStones
