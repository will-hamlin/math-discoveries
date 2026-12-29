import Openings

/-! Enumerate starts only for a fixed display size. Use one-based
coordinates throughout the output list. -/
namespace Chain

def startsIn (a : Machine) (n : Nat) : List (Nat × Nat) :=
  (List.range a.g.length).flatMap fun r =>
    ((List.range n).filter fun x =>
      a.fin (a.read 0 (single x r (n-1-x)))).map fun x => (r+1,x+1)

theorem start_list {a : Machine} (h : Kernel a.g (a.yes 0)) (n r x : Nat) :
    (r+1,x+1) ∈ startsIn a n ↔
      r < a.g.length ∧ x < n ∧ Losing a.g (single x r (n-1-x)) := by
  simp only [startsIn,List.mem_flatMap,List.mem_range,List.mem_map,List.mem_filter,
    Prod.mk.injEq,Nat.add_right_cancel_iff]
  constructor
  · rintro ⟨_,hr,_,⟨hx,hf⟩,rfl,rfl⟩
    exact ⟨hr,hx,(h.correct (single_along _ _ _ hr)).mpr hf⟩
  · rintro ⟨hr,hx,hp⟩
    exact ⟨_,hr,_,⟨hx,(h.correct (single_along _ _ _ hr)).mp hp⟩,rfl,rfl⟩

end Chain
