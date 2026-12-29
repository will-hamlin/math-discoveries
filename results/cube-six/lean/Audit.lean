import Game
import Classification

-- Restate the results in terms of the rules and the explicit winning boards.
theorem checkedCube : CubeSix.Goal := CubeSix.first_player
theorem checkedStrategy : CubeSix.ThirdGoal := CubeSix.third_move
open CubeSix in
theorem checkedPuzzle :
    let result := [3,5,6,9,10,12,17,18,20,24,33,34,36,40,48].map
      (fun i : Square => ball ||| single i)
    result.length = 15 ∧ result.Nodup ∧
    ∀ t, (Move ball t ∧ ¬Wins t) ↔ t ∈ result := CubeSix.exactly_fifteen
theorem checkedClassification : CubeSix.Classification := CubeSix.all_third_moves
#print axioms checkedClassification
#print axioms checkedPuzzle
#print axioms checkedCube
#print axioms checkedStrategy
