import Proof

namespace LinkStones

/-- All squares except A1, B1, A2 and C3 are occupied. -/
def puzzle : Board := ~~~((1 : Board) ||| 2 ||| (1 <<< 8) ||| (1 <<< 18))
def c3 : Board := (1 : Board) <<< 18

/-- The diagram has three playable squares. Only C3 avoids exposing A1. -/
theorem puzzle_squares :
    boundary puzzle = (2 ||| ((1 : Board) <<< 8) ||| c3) ∧
    (shape puzzle).2 = c3 := by
  decide +kernel

/-- Taking C3 alone is legal and leaves a loss. Every winning move does this. -/
theorem only_c3 :
    Move puzzle (puzzle ||| c3) ∧ ¬Wins (puzzle ||| c3) ∧
    ∀ t : Board, Move puzzle t → ¬Wins t → t = puzzle ||| c3 := by
  refine ⟨(legal_iff _ _).mpr (by unfold legal; decide +kernel),
    (empty_boundary 0).losing _ (by decide +kernel) (by decide +kernel), ?_⟩
  intro t ht lose
  obtain ⟨m, hm, hb, rfl⟩ := legal_decompose ((legal_iff _ _).mp ht)
  have clean : spare (puzzle ||| m) = 0 :=
    Classical.byContradiction fun h => lose (win_spare _ h)
  have subm := no_trap_move hb clean
  rw [puzzle_squares.2] at subm
  have single : ∀ i : Square, has c3 i ↔ i = 18 := by
    unfold has
    decide +kernel
  have atC3 : has m 18 := by
    apply Classical.byContradiction
    intro h
    apply hm
    apply extBoard
    intro i
    have eq : has m i → i = 18 := fun hi => (single i).mp (subm i hi)
    simp only [has_zero]
    exact iff_false_intro (fun hi => h ((eq hi) ▸ hi))
  have same : m = c3 := by
    apply extBoard
    intro i
    refine ⟨subm i, ?_⟩
    intro h
    rw [(single i).mp h]
    exact atC3
  rw [same]

#print axioms only_c3

end LinkStones
