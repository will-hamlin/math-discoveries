import Border

namespace Pass.Nim
set_option maxHeartbeats 1200000

theorem window (x : Piles) (n : Nat) (h : peak x≤n) (m : mass x≤n+4)
    (k : 2≤n) : nim.pairs x n ∧ nim.shifts x (n+1) := by
  induction eq : mass x using Nat.strongRecOn generalizing x n with
  | ind r ih =>
    by_cases b : peak x=n ∨ n≤2
    · exact (border x n h m b).1 k
    obtain ⟨j,rfl⟩ : ∃ j,n=j+1 := ⟨n-1,by omega⟩
    apply nim.transfer x j
    · intro y l
      have z := one_less (show y∈one x from l)
      exact ⟨(ih (mass y) (by omega) y j (by omega) (by omega) (by omega) rfl).1,
        (ih (mass y) (by omega) y (j+1) (by omega) (by omega) (by omega) rfl).1⟩
    · intro y l
      have z := two_less (show y∈two x from l)
      have a := ih (mass y) (by omega) y j (by omega) (by omega) (by omega) rfl
      have c := ih (mass y) (by omega) y (j+1) (by omega) (by omega) (by omega) rfl
      exact ⟨.inr a.1,a.2,c.2⟩

theorem period (x : Piles) (n : Nat) (h : peak x≤n) (m : mass x≤n+3) :
    D x (n+2)=D x n+2 := by
  by_cases b : peak x=n ∨ n≤2
  · exact (border x n h (by omega) b).2 m
  obtain ⟨j,rfl⟩ : ∃ j,n=j+1 := ⟨n-1,by omega⟩
  exact (window x j (by omega) (by omega) (by omega)).2

theorem answered : Target := by
  refine ⟨period,?_,?_⟩
  · exact checked [0,0,0,0] 1 1 (by decide) (by decide) (by decide)
  · exact checked [0,0,0,0] 1 3 (by decide) (by decide) (by decide)

theorem repeat_pairs (x : Piles) (n t : Nat) (h : peak x≤n) (m : mass x≤n+3) :
    D x (n+2*t)=D x n+2*t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [show n+2*(t+1)=n+2*t+2 by omega,period x (n+2*t) (by omega) (by omega),ih]
    omega

theorem puzzle (t : Nat) : D [0,0,0,0,0] (3+2*t)=5+2*t := by
  rw [repeat_pairs _ _ _ (by decide) (by decide),answered.2.2]

/-- Decrement the large pile only, one singleton only, two singletons,
or one of each, in that order. Only the last option leaves even length. -/
theorem openings (t : Nat) :
    D [0,0,0,0,0] (2+2*t)=5+2*t ∧
    D [0,0,0,0] (3+2*t)=5+2*t ∧
    D [0,0,0] (3+2*t)=5+2*t ∧
    D [0,0,0,0] (2+2*t)=4+2*t := by
  have a : D [0,0,0,0,0] 2=5 := checked [0,0,0,0] 1 2 (by decide) (by decide) (by decide)
  have b : D [0,0,0,0] 3=5 := checked [0,0,0] 1 3 (by decide) (by decide) (by decide)
  have c : D [0,0,0] 3=5 := checked [0,0] 1 3 (by decide) (by decide) (by decide)
  have d : D [0,0,0,0] 2=4 := checked [0,0,0] 1 2 (by decide) (by decide) (by decide)
  refine ⟨?_,?_,?_,?_⟩
  · rw [repeat_pairs _ _ _ (by decide) (by decide),a]
  · rw [repeat_pairs _ _ _ (by decide) (by decide),b]
  · rw [repeat_pairs _ _ _ (by decide) (by decide),c]
  · rw [repeat_pairs _ _ _ (by decide) (by decide),d]

theorem million :
    D [0,0,0,0,0] 1000001 = 1000003 ∧
    1000006 - D [0,0,0,0,0] 1000001 = 3 := by
  have k : D [0,0,0,0,0] 1000001 = 1000003 := puzzle 499999
  exact ⟨k,by omega⟩

end Pass.Nim
