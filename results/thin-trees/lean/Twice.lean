import Arena

/-! A chain of length at least the height doubles every reachable value into a pair. -/
namespace StoneValues.Thin
open Classical Graph
noncomputable section

namespace Arena
variable {X : Type} (G : Arena X) {x y : X}

/-- On each sufficiently long chain the high bits are the original number. -/
theorem quotient (x : X) (n : Nat) (h : G.height x≤n) :
    G.row x n / 2=G.number x := by
  induction eq : G.height x using Nat.strongRecOn generalizing x n with
  | ind l ih =>
    have child {y : X} (a : G.move x y) (m : Nat) (v : n≤m+1) :
        G.row y m / 2=G.number y := by
      have := G.down a
      exact ih (G.height y) (by omega) y m (by omega) rfl
    have low : 2*G.number x≤G.row x n := by
      apply Nat.le_of_not_gt; intro r
      obtain ⟨y,t,p⟩ := (G.rating x).1.2 (G.row x n/2) (by omega)
      have a := G.down t
      cases n with
      | zero => omega
      | succ b =>
        have j := child t b (by omega)
        have k := child t (b+1) (by omega)
        have d := G.straight y b
        have c := G.cross t b
        have s := G.side t (b+1)
        omega
    have high (v : Nat) (u : v/2=G.number x) (e : v<G.row x n) :
        G.row x (n-1)=v := by
      obtain ⟨⟨y,m⟩,a,p⟩ := (G.extend.rating (x,n)).1.2 v e
      change G.row y m=v at p
      rcases a with ⟨t,q⟩|⟨t,q⟩ <;> dsimp at t q
      · have j := child t m (by omega)
        have d := G.different t
        omega
      · subst y
        rwa [show n-1=m by omega]
    by_cases b : G.row x n≤2*G.number x+1
    · omega
    have a := high (2*G.number x) (by omega) (by omega)
    have c := high (2*G.number x+1) (by omega) (by omega)
    omega

theorem pair (x : X) (n : Nat) (h : G.height x≤n) :
    (G.row x n=2*G.number x ∧ G.row x (n+1)=2*G.number x+1) ∨
    (G.row x (n+1)=2*G.number x ∧ G.row x n=2*G.number x+1) := by
  have a := G.quotient x n h
  have b := G.quotient x (n+1) (by omega)
  have d := G.straight x n
  omega

theorem period (x : X) (n : Nat) (h : G.height x≤n) :
    G.row x (n+1+1)=G.row x n := by
  have a := G.pair x n h
  have b := G.pair x (n+1) (by omega)
  omega

theorem full (x : X) (e : G.number x=G.height x) :
    G.row x (G.height x)=2*G.height x ∧ G.row x (G.height x+1)=2*G.height x+1 := by
  have u := G.row_bound x (G.height x)
  have a := G.pair x (G.height x) (Nat.le_refl _)
  omega

end Arena

end
end StoneValues.Thin
