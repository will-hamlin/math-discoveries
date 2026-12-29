import Cazenave

/-! Match each theorem with its statement file, then list the axioms used. -/

example : BridgeQuestion.Goal := BridgeRadius.answered
example : RankQuestion.Goal := fun H ↦ RandicGap.Removal.answered H
example : TailQuestion.Goal := CliqueTails.answered
example : RadiusQuestion.Goal := fun H ↦ RadiusGap.answered H
example : DiameterQuestion.Goal := fun H ↦ DiameterGap.answered H

example : RankBounds.Goal := RankBounds.answered
example : RankBounds.Corrected := RankBounds.corrected

#print axioms RankBounds.answered
#print axioms RankBounds.corrected
#print axioms RankBounds.gap_lower
#print axioms BridgeRadius.answered
#print axioms RandicGap.Removal.answered
#print axioms CliqueTails.answered
#print axioms RadiusGap.answered
#print axioms DiameterGap.answered
#print axioms DiameterGap.degree_answered
