import Ones

namespace Caps
open Pass
set_option maxHeartbeats 1500000

/-- Local hypotheses needed by the induction for a move cap k. -/
structure Boundary (k : Nat) : Prop where
  tiny : ∀ x : Board,∀ n : Nat,high x≤n → n≤1 → x.sum+1≤n+2*k →
    L k ((n+2)::x)=L k (n::x)+2
  tie : ∀ x : Board,∀ n : Nat,high x≤n → 2≤n → x.sum≤n+2*k →
    (high x=n ∨ n=2) →
    L k ((n+2)::x)=L k (n::x)+2 ∧ L k ((n+3)::x)=L k ((n+1)::x)+2

theorem big_base {k : Nat} (hk : 5≤k) : Boundary k := by
  constructor
  · intro x n h t m
    rcases (show n=0 ∨ n=1 by omega) with rfl | rfl
    · exact empty hk x (by omega)
    · exact (ones hk x h (by omega)).1 (by omega)
  · intro x n h l m b
    have z (i : Nat) : Zone k (i::x) := by
      rcases b with b|b
      · exact edge_zone hk x i (by omega)
      · exact small_zone hk x i (by omega)
    exact ⟨local_period (by omega : 2≤k) x l (z _) (z _) (by omega),
      local_period (by omega : 2≤k) x (by omega : 2≤n+1) (z _) (z _) (by omega)⟩

theorem window {k : Nat} (hk : 1≤k) (b : Boundary k) (x : Board) (n : Nat)
    (h : high x≤n) (l : 2≤n) (m : x.sum≤n+2*k) :
    (game k).pairs x n ∧ (game k).shifts x (n+1) := by
  induction e : x.sum using Nat.strongRecOn generalizing x n with
  | ind r ih =>
    by_cases f : high x=n ∨ n=2
    · obtain ⟨a,c⟩ := b.tie x n h l m f
      rw [equal k hk,equal k hk] at a c
      unfold Arena.pairs Arena.duo Arena.shifts
      change better ((game k).D x (n+2)) ((game k).D x (n+3)) = _ ∧ (game k).D x (n+3)=_
      rw [a,c]; exact ⟨same_plus _ _,rfl⟩
    obtain ⟨j,rfl⟩ : ∃ j,n=j+1 := ⟨n-1,by omega⟩
    apply (game k).transfer x j
    · rintro y ⟨t,q,u,v⟩
      have := q.sum
      exact ⟨(ih y.sum (by omega) y j (by omega) (by omega) (by omega) rfl).1,
        (ih y.sum (by omega) y (j+1) (by omega) (by omega) (by omega) rfl).1⟩
    · rintro y ⟨_,q⟩
      have := q.sum
      have a := ih y.sum (by omega) y j (by omega) (by omega) (by omega) rfl
      have c := ih y.sum (by omega) y (j+1) (by omega) (by omega) (by omega) rfl
      exact ⟨.inr a.1,a.2,c.2⟩

theorem from_boundary {k : Nat} (hk : 1≤k) (b : Boundary k) : Period k := by
  intro x n h m
  by_cases t : n≤1
  · exact b.tiny x n h t m
  by_cases e : high x=n ∨ n=2
  · exact (b.tie x n h (by omega) (by omega) e).1
  obtain ⟨j,rfl⟩ : ∃ j,n=j+1 := ⟨n-1,by omega⟩
  rw [equal k hk,equal k hk]
  exact (window hk b x j (by omega) (by omega) (by omega)).2

theorem longer_winner {k : Nat} (hk : 1≤k) (b : Boundary k)
    (x : Board) (n : Nat) (h : high x≤n) (l : 2≤n) (m : x.sum≤n+2*k) :
    L k ((n+2)::x)%2=L k (n::x)%2 := by
  rw [equal k hk,equal k hk]
  obtain ⟨s,r⟩ := window hk b x n h l m
  by_cases e : (game k).D x (n+2)%2=0
  · have t := (game k).recover x n s e
    unfold Arena.shifts at t; omega
  by_cases a : (game k).D x n%2=0
  · have u : (game k).D x (n+1)%2=1 := by
      by_cases v : (game k).D x (n+1)%2=0
      · have := ((game k).law x (n+1)).delay v _ (.inl ⟨n,rfl,rfl⟩); omega
      · omega
    change (game k).D x (n+3)=(game k).D x (n+1)+2 at r
    have v : (game k).D x (n+3)%2=1 := by omega
    unfold Arena.pairs Arena.duo at s
    rw [eo a u,oo (show (game k).D x (n+2)%2=1 by omega) v] at s
    omega
  omega

theorem big {k : Nat} (hk : 5≤k) : Period k ∧ Witness k :=
  ⟨from_boundary (by omega) (big_base hk),sharp hk⟩

end Caps
