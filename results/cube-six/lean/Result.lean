import Table

namespace CubeSix

theorem has_single (i j : Square) : has (single i) j ↔ j = i := by
  simp [has,single,j.isLt,Fin.ext_iff]
  omega


theorem ball_eq : ball = single 0 ||| near (single 0) := by decide +kernel

/-- The adjacent coordinate exchanges sending 000011 to each pair. -/
private def route (i : Square) : List Nat :=
  match i.val with
  | 3 => []
  | 5 => [7]
  | 6 => [7,6]
  | 9 => [7,8]
  | 10 => [7,6,8]
  | 17 => [7,8,9]
  | 12 => [7,6,8,7]
  | 18 => [7,6,8,9]
  | 33 => [7,8,9,10]
  | 20 => [7,6,8,7,9]
  | 34 => [7,6,8,9,10]
  | 24 => [7,6,8,7,9,8]
  | 36 => [7,6,8,7,9,10]
  | 40 => [7,6,8,7,9,8,10]
  | 48 => [7,6,8,7,9,8,10,9]
  | _ => []

private theorem checked_pairs : ∀ i : Square, ball.getLsbD i.val = false →
    (near ball).getLsbD i.val = true →
    transport (route i) 0x10001011f = ball ||| single i := by
  decide +kernel

private theorem extension : ∀ j : Square, (near (single 0)).getLsbD j.val = true →
    ∃ i : Square, ball.getLsbD i.val = false ∧ neighbours i j := by
  decide +kernel

theorem third_move : ThirdGoal := by
  intro s hs
  obtain ⟨ne,sub1,inside⟩ := (legal_sub _ _).mp ((legal_iff _ _).mp hs)
  rw [← ball_eq] at inside
  have pair : ∃ i, eligible s i := by
    have newer : ∃ j, has s j ∧ ¬has (single 0) j := by
      apply Classical.byContradiction
      intro hn
      apply ne
      apply extBoard
      intro j
      exact ⟨sub1 j,fun h => Classical.byContradiction fun g => hn ⟨j,h,g⟩⟩
    obtain ⟨j,a,b⟩ := newer
    have hb := inside j a
    rw [ball_eq,has_or] at hb
    obtain ⟨i,hi,ij⟩ := extension j (hb.resolve_left b)
    exact ⟨i,hi,j,a,ij⟩
  refine ⟨pair,?_⟩
  rintro i ⟨hi,nearby⟩
  have hnear : has (near s) i := (has_near s i).mpr nearby
  have out : ¬has ball i := by simp only [has,hi]; decide
  constructor
  · rw [legal_iff,legal_sub]
    have hball : sub ball (s ||| near s) := by
      rw [ball_eq]
      intro k hk
      rw [has_or] at hk ⊢
      exact hk.imp (sub1 k) (near_mono sub1 k)
    refine ⟨?_,fun j hj => (has_or _ _ _).mpr (.inl (inside j hj)),?_⟩
    · intro e
      exact out (inside i (by rw [e,has_or,has_single]; exact .inr rfl))
    · intro j hj
      rw [has_or,has_single] at hj
      rcases hj with h|rfl
      · exact hball j h
      · exact (has_or _ _ _).mpr (.inr hnear)
  · rw [← checked_pairs i hi (near_mono inside i hnear),transport_win]
    exact after_three

theorem first_player : Goal := by
  apply every_opening
  intro win
  obtain ⟨s,hs,hw⟩ := (wins_iff _).mp win
  obtain ⟨⟨i,hi⟩,h⟩ := third_move s ((legal_iff _ _).mpr hs)
  obtain ⟨ha,hb⟩ := h i hi
  exact hw ((wins_iff s).mpr ⟨_,(legal_iff _ _).mp ha,hb⟩)

#print axioms third_move
#print axioms first_player

end CubeSix
