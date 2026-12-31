import Obstruction

namespace Six
set_option maxHeartbeats 2800000

/-- On this larger region the centre gap only needs to be positive. -/
theorem repeat_center (a b c d h k : Nat) (sa : a ≤ 8) (sq : 2*a+b-d ≤ 16)
    (r : rem3 a b d h = 2) (u : c > 0) :
    losing (board a b (c+2*k) d h) ↔ losing (board a b c d h) := by
  have pc : (c+2*k)%2 = c%2 := by omega
  have sc : Tail.center (c+2*k) = Tail.center c := by
    unfold Tail.center
    split <;> split <;> omega
  rw [Tail.formula a b _ d h sa sq r, Tail.formula a b c d h sa sq r]
  simp only [Tail.label, pc, sc]

private theorem child (r a b c d h k : Nat) (sa : a ≤ 8) (sq : 2*a+b-d ≤ 16)
    (m : rem3 a b d h = 2) (u : c > 0) :
    losing (raised r (board a b (c+2*k) d h)) ↔ Tail.label a b c d h = true := by
  rw [raise_all, repeat_center a b c d h k sa sq m u, Tail.formula a b c d h sa sq m]

def start (k : Nat) : Board := ⟨1,8,8,10+2*k,10+2*k,13+2*k⟩
def reply (k : Nat) : Board := ⟨1,7,8,9+2*k,9+2*k,13+2*k⟩

theorem before : losing ⟨1,8,8,8,8,11⟩ :=
  (raise_all (board 7 0 0 0 3) 1).mpr remainder_two.1

private theorem branches (k : Nat) (y : Board) (s : step (start k) y) :
    y = ⟨0,7,7,10+2*k,10+2*k,13+2*k⟩ ∨
    y = ⟨0,7,8,9+2*k,10+2*k,13+2*k⟩ ∨
    y = ⟨0,7,8,10+2*k,10+2*k,12+2*k⟩ ∨
    y = ⟨0,8,8,9+2*k,9+2*k,13+2*k⟩ ∨
    y = ⟨0,8,8,9+2*k,10+2*k,12+2*k⟩ ∨
    y = ⟨1,7,7,9+2*k,10+2*k,13+2*k⟩ ∨
    y = ⟨1,7,7,10+2*k,10+2*k,12+2*k⟩ ∨
    y = ⟨1,7,8,9+2*k,9+2*k,13+2*k⟩ ∨
    y = ⟨1,7,8,9+2*k,10+2*k,12+2*k⟩ ∨
    y = ⟨1,8,8,9+2*k,9+2*k,12+2*k⟩ := by
  rcases y with ⟨z,a,b,c,d,e⟩
  simp only [step,start,sorted,unitDrop,total] at s
  have Z : z=0 ∨ z=1 := by omega
  have AB : (a=7 ∧ b=7) ∨ (a=7 ∧ b=8) ∨ (a=8 ∧ b=8) := by omega
  have CD : (c=9+2*k ∧ d=9+2*k) ∨ (c=9+2*k ∧ d=10+2*k) ∨
      (c=10+2*k ∧ d=10+2*k) := by omega
  rcases Z with rfl|rfl <;>
    rcases AB with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases CD with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    first
    | (exfalso; omega)
    | (have h : e=12+2*k := by omega
       subst e
       simp)
    | (have h : e=13+2*k := by omega
       subst e
       simp)

/-- Two labelled openings give this one sorted result, for every k. -/
theorem puzzle (k : Nat) (y : Board) :
    step (start k) y ∧ losing y ↔ y = reply k := by
  have good : losing (reply k) := by
    have e : reply k = raised 1 (board 6 1 (1+2*k) 0 4) := by
      simp only [reply,raised,board,Board.mk.injEq]
      repeat' first | constructor | rfl | omega
    rw [e, child _ _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)]
    decide +kernel
  constructor
  · rintro ⟨s,l⟩
    rcases branches k y s with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · have e : ⟨0,7,7,10+2*k,10+2*k,13+2*k⟩ = raised 0 (board 7 0 (3+2*k) 0 3) := by
        simp only [raised,board,Board.mk.injEq]
        repeat' first | constructor | rfl | omega
      rw [e, child _ _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)] at l
      exact absurd l (by decide +kernel)
    · have e : ⟨0,7,8,9+2*k,10+2*k,13+2*k⟩ = raised 0 (board 7 1 (1+2*k) 1 3) := by
        simp only [raised,board,Board.mk.injEq]
        repeat' first | constructor | rfl | omega
      rw [e, child _ _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)] at l
      exact absurd l (by decide +kernel)
    · have e : ⟨0,7,8,10+2*k,10+2*k,12+2*k⟩ = raised 0 (board 7 1 (2+2*k) 0 2) := by
        simp only [raised,board,Board.mk.injEq]
        repeat' first | constructor | rfl | omega
      rw [e, child _ _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)] at l
      exact absurd l (by decide +kernel)
    · have e : ⟨0,8,8,9+2*k,9+2*k,13+2*k⟩ = raised 0 (board 8 0 (1+2*k) 0 4) := by
        simp only [raised,board,Board.mk.injEq]
        repeat' first | constructor | rfl | omega
      rw [e, child _ _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)] at l
      exact absurd l (by decide +kernel)
    · have e : ⟨0,8,8,9+2*k,10+2*k,12+2*k⟩ = raised 0 (board 8 0 (1+2*k) 1 2) := by
        simp only [raised,board,Board.mk.injEq]
        repeat' first | constructor | rfl | omega
      rw [e, child _ _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)] at l
      exact absurd l (by decide +kernel)
    · have e : ⟨1,7,7,9+2*k,10+2*k,13+2*k⟩ = raised 1 (board 6 0 (2+2*k) 1 3) := by
        simp only [raised,board,Board.mk.injEq]
        repeat' first | constructor | rfl | omega
      rw [e, child _ _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)] at l
      exact absurd l (by decide +kernel)
    · have e : ⟨1,7,7,10+2*k,10+2*k,12+2*k⟩ = raised 1 (board 6 0 (3+2*k) 0 2) := by
        simp only [raised,board,Board.mk.injEq]
        repeat' first | constructor | rfl | omega
      rw [e, child _ _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)] at l
      exact absurd l (by decide +kernel)
    · rfl
    · have e : ⟨1,7,8,9+2*k,10+2*k,12+2*k⟩ = raised 1 (board 6 1 (1+2*k) 1 2) := by
        simp only [raised,board,Board.mk.injEq]
        repeat' first | constructor | rfl | omega
      rw [e, child _ _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)] at l
      exact absurd l (by decide +kernel)
    · have e : ⟨1,8,8,9+2*k,9+2*k,12+2*k⟩ = raised 1 (board 7 0 (1+2*k) 0 3) := by
        simp only [raised,board,Board.mk.injEq]
        repeat' first | constructor | rfl | omega
      rw [e, child _ _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)] at l
      exact absurd l (by decide +kernel)
  · rintro rfl
    refine ⟨?_,good⟩
    simp only [step,start,reply,sorted,unitDrop,total]
    omega

end Six
