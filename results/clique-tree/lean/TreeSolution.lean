import Reply

/-! Strong solution of LinkStones on a finite tree times a complete graph. -/
namespace Rooms
open Classical
noncomputable section
variable {n m : Nat} {E : Graph n} {r : Fin n} {s t : State n m}

/-- The opening is a single seat in room r. -/
inductive Reached (E : Graph n) (r : Fin n) : State n m → Prop
  | opening (i : Fin m) : Reached E r (start r i)
  | later {s t : State n m} : Reached E r s → Move E s t → Reached E r t

namespace Rooting
variable (T : Rooting E r)

theorem active_of_reached (h : Reached E r s) : T.Active s := by
  induction h with
  | opening i => exact T.at_start i
  | later _ h ih => exact T.active_grow ih h.2

/-- All parent-closed positions. The old labels do not affect the outcome. -/
theorem solved {s : State n m} (hs : T.Active s) : Losing E s ↔ T.Balanced s := by
  rw [Losing]
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    obtain ⟨t,hm,ht⟩ := T.reply hs hn
    apply h t hm
    exact (solved (T.active_grow hs hm.2)).mpr ht
  · intro hb t h ht
    exact T.no_move hs hb h ((solved (T.active_grow hs h.2)).mp ht)
termination_by remaining s
decreasing_by all_goals exact Move.decrease (by assumption)

/-- A test for every reachable position, and for each possible winning reply. -/
theorem all_turns (h : Reached E r s) :
    (Losing E s ↔ T.Balanced s) ∧
    (¬ Losing E s → ∃ t, Move E s t ∧ Losing E t) ∧
    (∀ t, Move E s t →
      (Losing E t ↔ ∀ v, number (t v) = T.plan s v)) := by
  have hs := T.active_of_reached h
  refine ⟨T.solved hs,?_,?_⟩
  · intro hn
    obtain ⟨t,hm,ht⟩ := T.reply hs (fun hb => hn ((T.solved hs).mpr hb))
    exact ⟨t,hm,(T.solved (T.active_grow hs hm.2)).mpr ht⟩
  · intro t hm
    exact (T.solved (T.active_grow hs hm.2)).trans (T.plan_iff hs hm.2)

/-- With one stone, the root is the only room to check. -/
theorem opening (i : Fin m) : Losing E (start r i) ↔ T.score m r = 1 := by
  have hr : number (start r i r) = 1 := by
    have eq : start r i r = fun j => j = i := by funext j; simp [start]
    rw [eq,singleton_count]
  rw [T.solved (T.at_start i)]
  constructor
  · intro h
    rw [← T.opening_target i,← h r (by omega),hr]
  · intro h v hv
    obtain ⟨j,hj⟩ := positive_iff.mp hv
    rw [hj.1,T.opening_target i,h,hr]

end Rooting

theorem tree_winner (roots : ∀ v, Rooting E v) (hm : 0 < m) :
    First E m ↔ ∃ v, (roots v).score m v = 1 := by
  constructor
  · rintro ⟨v,i,h⟩
    exact ⟨v,((roots v).opening i).mp h⟩
  · rintro ⟨v,h⟩
    exact ⟨v,⟨0,hm⟩,((roots v).opening _).mpr h⟩

end
end Rooms
