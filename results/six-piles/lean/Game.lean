import Goal
import Formula

namespace Six

def board (a b c d h : Nat) : Board :=
  ⟨0, a, a+b, a+b+c, a+b+c+d, a+b+c+d+h⟩

def after (a b c d h : Nat) (p : Pick) : Board :=
  board (a-p.i) (b+p.i-p.j) (c+p.j-p.k) (d+p.k-p.l) (h+p.l-p.m)

theorem residue (a b c d h : Nat) :
    total (board a b c d h) % 3 = rem3 a b d h := by
  unfold rem3
  simp only [board,total]
  omega

theorem move {a b c d h : Nat} {p : Pick} (v : p.valid)
    (m : allowed a b c d h p) : step (board a b c d h) (after a b c d h p) := by
  unfold allowed at m
  unfold Pick.valid at v
  simp only [step,after,board,sorted,unitDrop,total]
  omega

theorem complete {a b c d h : Nat} {y : Board} (t : step (board a b c d h) y) :
    ∃ p ∈ picks, allowed a b c d h p ∧ after a b c d h p = y := by
  rcases y with ⟨z,A,B,C,D,H⟩
  simp only [step,board,sorted,unitDrop,total] at t
  refine ⟨⟨a-A,a+b-B,a+b+c-C,a+b+c+d-D,a+b+c+d+h-H⟩, mem_picks.mpr ?_, ?_, ?_⟩
  · simp only [Pick.valid]; omega
  · simp only [allowed]; omega
  · simp only [after,board,Board.mk.injEq]; omega

def allUp (x : Board) : Board :=
  ⟨x.w+1, x.a+1, x.b+1, x.c+1, x.d+1, x.e+1⟩

theorem lift_step {x y : Board} (t : step x y) : step (allUp x) (allUp y) := by
  simp only [step,allUp,sorted,unitDrop,total] at *
  omega

theorem complement {x y : Board} (t : step (allUp x) y) : step y x := by
  simp only [step,allUp,sorted,unitDrop,total] at *
  omega

/-- A move from the larger board can be answered on the other three piles. -/
theorem raise_one (x : Board) : losing (allUp x) ↔ losing x := by
  induction eq : total x using Nat.strongRecOn generalizing x with
  | ind n ih =>
    constructor
    · intro h
      rw [losing] at h ⊢
      intro y t hy
      have l : total y < n := by unfold step at t; omega
      exact h (allUp y) (lift_step t) ((ih _ l y rfl).mpr hy)
    · intro h
      rw [losing]
      intro y t hy
      rw [losing] at hy
      exact hy x (complement t) h

def raised (n : Nat) (x : Board) : Board :=
  ⟨n+x.w,n+x.a,n+x.b,n+x.c,n+x.d,n+x.e⟩

theorem raise_all (x : Board) (n : Nat) : losing (raised n x) ↔ losing x := by
  induction n with
  | zero => simp [raised]
  | succ n ih =>
    have e : raised (n+1) x = allUp (raised n x) := by
      simp only [raised,allUp,Board.mk.injEq]
      omega
    rw [e,raise_one,ih]

end Six
