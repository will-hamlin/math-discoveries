import TailLocal

namespace Six

/-- On one family the only losing member is the original position.
There is no upper bound on either parameter. -/
theorem obstruction (b c : Nat) :
    losing (board 7 b c b 3) ↔ b=0 ∧ c=0 := by
  rw [Tail.formula _ _ _ _ _ (by decide) (by omega) (by unfold rem3; omega)]
  have q : 2*7+b-b = 14 := by omega
  have test : ∀ i : Fin 4, ∀ j : Fin 3,
      Tail.data.testBit ((((7*16+14-1)*4+i.val)*3+j.val)*5+1) = true ↔
        i.val = 0 ∧ j.val = 0 := by decide +kernel
  have i : Tail.low b < 4 := by unfold Tail.low; split <;> omega
  have j : Tail.center c < 3 := by unfold Tail.center; split <;> omega
  have e := test ⟨_,i⟩ ⟨_,j⟩
  have bi : Tail.low b = 0 ↔ b=0 := by unfold Tail.low; split <;> omega
  have cj : Tail.center c = 0 ↔ c=0 := by unfold Tail.center; split <;> omega
  simp only [Tail.label, q, show min b b = b by omega]
  exact e.trans (and_congr bi cj)

theorem remainder_two :
    losing ⟨0,7,7,7,7,10⟩ ∧ ¬ losing ⟨0,7,7,9,9,12⟩ := by
  exact ⟨(obstruction 0 0).mpr ⟨rfl,rfl⟩,
    fun h => absurd ((obstruction 0 2).mp h).2 (by decide)⟩

end Six
