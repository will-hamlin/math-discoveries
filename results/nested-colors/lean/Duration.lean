import Project
namespace Nested
open Seven.Clock Pass
set_option maxHeartbeats 1800000

theorem Cut.eq {s : Nat} {x y : Board} (h : Cut s x y) (w : mass x=mass y) : x=y := by
  induction h with
  | nil => rfl
  | @cons s d n m x y l u h ih =>
    rw [mass,mass] at w
    have := h.info
    rw [show n=m by omega,ih (by omega)]

theorem descent {x y : Board} (g : go x y) :
    (lo x=hi x → lo y+1=hi y ∧ hi y=lo x) ∧
    (lo y=hi y → lo x+1=hi x ∧ hi y=lo x) := by
  have := interlace g
  have := adjacent x
  have := adjacent y
  omega

theorem landing (x : Board) (g : lo x<hi x) :
    ∃ y,go x y ∧ lo y=lo x ∧ hi y=lo x := by
  obtain ⟨y,h,l,u⟩ := project x
  refine ⟨y,⟨h,?_⟩,l,u⟩
  have := h.info
  by_cases t : mass x=mass y
  · have e := h.eq t
    rw [e] at g
    omega
  omega

theorem formula (x : Board) : length x=prediction x := by
  induction e : mass x using Nat.strongRecOn generalizing x with
  | ind n ih =>
    have v := adjacent x
    have sub (y : Board) (g : go x y) : length y=lo y+hi y :=
      ih (mass y) (by have := g.2;omega) y rfl
    apply rule_eq (law x)
    unfold prediction
    constructor
    · intro h
      by_cases t : lo x=hi x
      · have m : 0<mass x := by
          by_cases k : mass x=0
          · have := zero k;omega
          · omega
        obtain ⟨y,g⟩ := play m
        have := (descent g).1 t
        have := sub y g
        exact ⟨_,⟨y,g,rfl⟩,by omega⟩
      · obtain ⟨y,g,l,u⟩ := landing x (by omega)
        have := sub y g
        exact ⟨_,⟨y,g,rfl⟩,by omega⟩
    · rintro h j ⟨y,g,rfl⟩
      have := (descent g).1 (by omega)
      have := sub y g;omega
    · rintro h j ⟨y,g,rfl⟩ k
      have := sub y g
      have := adjacent y
      have := (descent g).2 (by omega)
      omega

theorem losing (x : Board) : length x%2=0 ↔ lo x=hi x := by
  rw [formula,prediction]
  have := adjacent x;omega

/-- From a losing board, every move has the same length. From a winning
board, every winning move has the same length. -/
theorem no_choice {x y : Board} (g : go x y)
    (h : length x%2=0 ∨ length y%2=0) : length x=length y+1 := by
  rw [losing,losing] at h
  rw [formula,formula,prediction,prediction]
  have := descent g
  omega

end Nested
