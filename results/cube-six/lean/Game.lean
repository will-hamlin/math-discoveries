import Std

/-! LinkStones on Q₆. A vertex is a six-bit string and a board records
the occupied vertices. A single set bit in the XOR means Hamming distance
one. Adjacency is tested against the board *before* the turn. -/
namespace CubeSix

abbrev Board := BitVec 64
abbrev Square := Fin 64

def neighbours (i j : Square) : Prop :=
  let d := i.val ^^^ j.val
  d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 8 ∨ d = 16 ∨ d = 32

def single (i : Square) : Board := (1 : Board) <<< i.val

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

/-- The first player can win from every choice of initial vertex.
After that one stone it is the second player's turn. -/
def Goal : Prop := ∀ i : Square, ¬Wins (single i)

/-- Zero and each of its six neighbors, at indices 0, 1, 2, 4, 8, 16 and 32. -/
def ball : Board := 0x100010117

def eligible (s : Board) (i : Square) : Prop :=
  ball.getLsbD i.val = false ∧ ∃ j : Square, s.getLsbD j.val = true ∧ neighbours i j

/-- With zero as the opening, after any second move, fill the rest of
the ball and take any one already reachable vertex outside it. -/
def ThirdGoal : Prop :=
  ∀ s, Move (single 0) s → (∃ i, eligible s i) ∧
    ∀ i, eligible s i → Move s (ball ||| single i) ∧ ¬Wins (ball ||| single i)

end CubeSix
