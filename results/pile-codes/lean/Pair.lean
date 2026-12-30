import Piles

/-! The long-chain lemma from thin-trees, specialized to lists of piles. -/
namespace PileCodes
open Classical
noncomputable section

variable {x y z : List Nat} {a b h k m n v : Nat}

/-- The quotient is independent of all new bits once the added pile
is at least as big as the sum already on the table. -/
theorem halve (x : List Nat) (n : Nat) (l : x.sum≤n) : g (n::x)/2=g x := by
  induction eq : x.sum using Nat.strongRecOn generalizing x n with
  | ind h ih =>
    have child {y : List Nat} (p : Step x y) (m : Nat) (e : n≤m+1) :
        g (m::y)/2=g y := by
      have := down p
      exact ih y.sum (by omega) y m (by omega) rfl
    have low : 2*g x≤g (n::x) := by
      apply Nat.le_of_not_gt; intro r
      obtain ⟨y,t,p⟩ := opt (x:=x) (n:=g (n::x)/2) (by omega)
      have a := down t
      cases n with
      | zero => omega
      | succ b =>
        have j := child t b (by omega)
        have k := child t (b+1) (by omega)
        have d := straight y b
        have c := diff (Step.both (n:=b) t)
        have s := diff (Step.tail (n:=b+1) t)
        omega
    have high (v : Nat) (u : v/2=g x) (e : v<g (n::x)) :
        g ((n-1)::x)=v := by
      obtain ⟨w,p,r⟩ := opt e
      cases p with
      | head => simpa using r
      | tail t =>
        have j := child t _ (Nat.le_succ _)
        have d := diff t
        omega
      | both t =>
        have j := child t _ (Nat.le_refl _)
        have d := diff t
        omega
    by_cases b : g (n::x)≤2*g x+1
    · omega
    have a := high (2*g x) (by omega) (by omega)
    have c := high (2*g x+1) (by omega) (by omega)
    omega

theorem pair (x : List Nat) (n : Nat) (h : x.sum≤n) :
    (g (n::x)=2*g x ∧ g ((n+1)::x)=2*g x+1) ∨
    (g ((n+1)::x)=2*g x ∧ g (n::x)=2*g x+1) := by
  have a := halve x n h
  have b := halve x (n+1) (by omega)
  have d := straight x n
  omega

theorem phase (e : g (x.sum::x)=2*g x) (h : x.sum≤n) :
    g (n::x)=2*g x+(n-x.sum)%2 := by
  induction n with
  | zero =>
    rw [show 0=x.sum from by omega]
    simpa using e
  | succ k ih =>
    by_cases l : x.sum≤k
    · have a := pair x k l
      specialize ih l
      omega
    · rw [show k+1=x.sum from by omega]
      simpa using e

end
end PileCodes
