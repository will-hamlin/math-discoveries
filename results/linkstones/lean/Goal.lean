import Common

-- The first player has placed a single stone at A1. It is the opponent's turn.
def CornerGoal : Prop := ¬ LinkStones.Wins (1 : LinkStones.Board)
