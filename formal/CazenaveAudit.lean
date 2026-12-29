import Cazenave

/-! Match each theorem with its statement file, then list the axioms used. -/

example : BridgeQuestion.Goal := BridgeRadius.answered
example : RankQuestion.Goal := fun H ↦ RandicGap.Removal.answered H
example : TailQuestion.Goal := CliqueTails.answered
example : RadiusQuestion.Goal := fun H ↦ RadiusGap.answered H
example : DiameterQuestion.Goal := fun H ↦ DiameterGap.answered H

example : RankBounds.Goal := RankBounds.answered
example : RankBounds.Corrected := RankBounds.corrected
example : RankBounds.SharpAtEachRank := RankBounds.sharp_at_each_rank
example : RankBounds.GapThreshold := RankBounds.gap_threshold
example : RankBounds.SharpQuadratic := RankBounds.sharp_quadratic
example : RankBounds.LapEquality := RankBounds.lap_equality
example : RankBounds.AdjEquality := RankBounds.adj_equality
example : RankBounds.QuadraticEquality := RankBounds.quadratic_equality

#print axioms RankBounds.answered
#print axioms RankBounds.corrected
#print axioms RankBounds.sharp_at_each_rank
#print axioms RankBounds.gap_threshold
#print axioms RankBounds.quadratic_deficit
#print axioms RankBounds.sharp_quadratic
#print axioms RankBounds.lap_equality
#print axioms RankBounds.adj_equality
#print axioms RankBounds.quadratic_equality
#print axioms RankBounds.gap_lower
#print axioms BridgeRadius.answered
#print axioms RandicGap.Removal.answered
#print axioms CliqueTails.answered
#print axioms RadiusGap.answered
#print axioms DiameterGap.answered
#print axioms DiameterGap.degree_answered
