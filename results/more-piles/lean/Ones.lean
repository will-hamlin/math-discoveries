import Exchange

namespace Caps
set_option maxHeartbeats 1400000

theorem low_ones {x : Board} (h : high x≤1) :
    O x=x.sum ∧ E x=0 ∧ U x=0 ∧ V x=0 := by
  induction x with
  | nil => exact ⟨rfl,rfl,rfl,rfl⟩
  | cons n x ih =>
    simp only [high] at h
    have := ih (by omega); have := cons n x
    rw [List.sum_cons];omega

theorem no_piles {x : Board} (h : high x=0) : x.sum=0 := by
  induction x with
  | nil => rfl
  | cons i x ih =>
    simp only [high] at h
    have := ih (by omega);rw [List.sum_cons];omega

theorem start_table {k : Nat} (hk : 5≤k) (x : Board) (h : Zone k x)
    (e : E x=0) (l : 0<O x) (r : O x≤2*k+2) (u : U x≤1)
    (s : x.sum=O x+2*U x) :
    L k x = if O x≤k then 1+2*U x else if O x=k+1 then 2+2*U x
      else if O x=2*k+2 ∧ U x=0 then 4 else 3+2*U x := by
  by_cases f : Cold k x
  · have a := scored (by omega : 2≤k) x h f
    simp only [Score,B,C,F] at a
    repeat' first | omega | split
  have n : O x≠k+1 := fun p => f (.inr (.inl ⟨p,e⟩))
  have m : ¬(O x=2*k+2 ∧ U x=0) := by
    intro g
    exact f (.inr (.inr ⟨by omega,by unfold F;omega,g.2⟩))
  obtain ⟨y,q,a,p⟩ := win_child (by omega : 2≤k) x h f
  obtain ⟨i,b,c,d,g,w,t,o,yx⟩ := desc q
  simp only [Can,Net,Score,B,C,F] at a g w
  simp only [if_neg m,if_neg n]
  rcases a with ⟨a,v⟩|⟨a,v⟩|⟨a,v⟩ <;> split <;> omega

theorem ones {k : Nat} (hk : 5≤k) (x : Board) (h : high x≤1) (m : x.sum≤2*k+1) :
    (x.sum≤2*k → L k (3::x)=L k (1::x)+2) ∧
    (x.sum=2*k+1 → L k (1::x)=4 ∧ L k (3::x)=5) := by
  obtain ⟨a,b,c,d⟩ := low_ones h
  have f : O (1::x)=O x+1 ∧ E (1::x)=E x ∧ U (1::x)=U x := ⟨rfl,rfl,rfl⟩
  have g : O (3::x)=O x+1 ∧ E (3::x)=E x ∧ U (3::x)=U x+1 := ⟨rfl,rfl,rfl⟩
  have z := start_table hk (1::x) (small_zone hk x 1 (by omega))
    (by omega) (by omega) (by omega) (by omega) (by rw [List.sum_cons];omega)
  have y := start_table hk (3::x) (small_zone hk x 3 (by omega))
    (by omega) (by omega) (by omega) (by omega) (by rw [List.sum_cons];omega)
  simp only [f.1,f.2.2,g.1,g.2.2,c,a,and_true] at z y
  split at z <;> split at y <;> repeat' first | omega | split at z | split at y

theorem empty {k : Nat} (hk : 5≤k) (x : Board) (h : high x=0) :
    L k (2::x)=L k (0::x)+2 := by
  have t := no_piles h
  have w := low_ones (show high x≤1 by omega)
  have p : Score k (0::x) 0 := by
    refine .inl ⟨show O x=0 by omega,.inl ⟨show E x≤k by omega,?_⟩⟩
    rw [List.sum_cons];omega
  have q : Score k (2::x) 2 := by
    refine .inl ⟨show O x=0 by omega,.inl ⟨show E x+1≤k by omega,?_⟩⟩
    rw [List.sum_cons];omega
  rw [(identified (by omega : 2≤k) (small_zone hk x 0 (by omega)) p).1,
    (identified (by omega : 2≤k) (small_zone hk x 2 (by omega)) q).1]

theorem sharp {k : Nat} (hk : 5≤k) : Witness k := by
  have hh (n : Nat) : high (List.replicate n 1)≤1 ∧ (List.replicate n 1).sum=n := by
    induction n with
    | zero => exact ⟨by decide,rfl⟩
    | succ j ih =>
      rw [List.replicate_succ,high,List.sum_cons]
      omega
  obtain ⟨t,s⟩ := hh (2*k+1)
  exact (ones hk _ t (by omega)).2 s

end Caps
