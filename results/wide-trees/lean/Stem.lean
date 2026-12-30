import Wood

/-! Pairing works even when a long path ends in an arbitrary forest. -/
namespace StoneValues.Thin.Wide
open Classical
noncomputable section

open Wood
variable {x y z a b c : Wood} {n h k : Nat}

def path : Nat → Wood → Wood
  | 0, y => y
  | n+1, y => bud (path n y)

abbrev arm (n : Nat) := path n empty

theorem path_mass (n : Nat) (y : Wood) : mass (path n y)=mass y+n := by
  induction n <;> simp_all [path,mass,Nat.add_assoc]

theorem path_zero (n : Nat) : g (arm n)=0 ↔ n%2=0 := by
  induction n with
  | zero => exact iff_of_true nil_g rfl
  | succ n ih =>
    change g (bud (arm n))=0 ↔ _
    rw [bud_zero]; omega

theorem halve (x t : Wood) (n : Nat) (h : mass x < n) :
    g (x ⋄ path n t) / 2=g x := by
  induction eq : mass x using Nat.strongRecOn generalizing x n with
  | ind l ih =>
    cases n with
    | zero => omega
    | succ n =>
      have child {y : Wood} (m : Step x y) (k : Nat) (v : n≤k) :
          g (y ⋄ path k t) / 2=g y := by
        have := shrinks m
        exact ih _ (by omega) y k (by omega) rfl
      have low : 2*g x≤g (x ⋄ bud (path n t)) := by
        apply Nat.le_of_not_gt; intro r
        obtain ⟨y,m,p⟩ := option (x:=x) (n:=g (x ⋄ bud (path n t))/2) (by omega)
        have j := child m n (by omega)
        have k := child m (n+1) (by omega)
        rw [path] at k
        have d := diff (Step.right (a:=y) (Step.take (a:=path n t)))
        have c := diff (Step.both m (Step.take (a:=path n t)))
        have s := diff (Step.left (b:=bud (path n t)) m)
        omega
      have high (v : Nat) (u : v/2=g x) (e : v<g (x ⋄ bud (path n t))) :
          g (x ⋄ path n t)=v := by
        obtain ⟨w,a,p⟩ := option e
        cases a with
        | left m =>
          have j := child m (n+1) (by omega)
          rw [path] at j
          have := diff m
          omega
        | right m => cases m; exact p
        | both m q =>
          cases q
          have j := child m n (by omega)
          have := diff m
          omega
      rw [path]
      by_cases b : g (x ⋄ bud (path n t))≤2*g x+1
      · omega
      have a := high (2*g x) (by omega) (by omega)
      have c := high (2*g x+1) (by omega) (by omega)
      omega

theorem consecutive (x t : Wood) (n : Nat) (h : mass x<n) :
    (g (x ⋄ path n t)=2*g x ∧ g (x ⋄ path (n+1) t)=2*g x+1) ∨
    (g (x ⋄ path (n+1) t)=2*g x ∧ g (x ⋄ path n t)=2*g x+1) := by
  have a := halve x t n h
  have b := halve x t (n+1) (by omega)
  have d := diff (Step.right (a:=x) (Step.take (a:=path n t)))
  rw [path] at b ⊢
  omega

theorem parity (h : mass x<n) (e : g x=0) : g (x ⋄ arm n)=n%2 := by
  have t := halve x empty n h
  change g (x ⋄ arm n) / 2=g x at t
  have a := zero x (arm n)
  rw [path_zero] at a
  omega

end
end StoneValues.Thin.Wide
