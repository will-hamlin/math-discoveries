import Common

namespace LinkStones

/-- The distances from the nearer horizontal and vertical edges,
    with the smaller distance listed first. -/
def distances (i : Square) : Nat × Nat :=
  let x := i.val % 8
  let y := i.val / 8
  let a := min x (7-x)
  let b := min y (7-y)
  (min a b, max a b)

/-- Corners win. Inside the rim, every square except the eight
    whose two edge distances are 2 and 3 wins. -/
def firstWins (i : Square) : Bool :=
  let p := distances i
  (p == (0,0)) || (p.1 != 0 && p != (2,3))

end LinkStones

open LinkStones

/-- The player about to move after the opening is the second player. -/
def OpeningGoal : Prop :=
  (∀ i : Square, ¬ Wins ((1 : Board) <<< i.val) ↔ firstWins i = true) ∧
  ((List.finRange 64).filter firstWins).length = 32
