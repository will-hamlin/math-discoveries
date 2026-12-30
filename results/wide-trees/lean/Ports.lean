import Gates

/-! Child counts of all internal vertices of the protection branches. -/
namespace StoneValues.Thin.Wide
open Classical
noncomputable section

open Wood
variable {x y z a b c : Wood} {n h k : Nat}

variable {r d i : Nat}

/-- Count the currently exposed roots, then check the child count at every vertex. -/
def roots : Wood → Nat
  | empty => 0
  | bud _ => 1
  | u ⋄ v => roots u + roots v

def safe (d : Nat) : Wood → Prop
  | empty => True
  | bud x => roots x≤d ∧ safe d x
  | u ⋄ v => safe d u ∧ safe d v

theorem stable (p : d≤k) (s : safe d x) : safe k x := by
  induction x with
  | empty => trivial
  | bud u ih => exact ⟨Nat.le_trans s.1 p,ih s.2⟩
  | join u v l r => exact ⟨l s.1,r s.2⟩

theorem path_safe (p : 1≤d) (s : safe d x) (b : roots x≤d) (n : Nat) :
    safe d (path n x) ∧ roots (path n x)≤d := by
  induction n with
  | zero => exact ⟨s,b⟩
  | succ n ih => exact ⟨⟨ih.2,ih.1⟩,p⟩

theorem plain (p : 1≤d) (n : Nat) : safe d (arm n) ∧ roots (arm n)≤1 := by
  cases n with
  | zero => exact ⟨trivial,Nat.zero_le _⟩
  | succ n =>
    exact ⟨(path_safe (x:=empty) p trivial (Nat.zero_le _) _).1,Nat.le_refl 1⟩

theorem small (p : 2≤d) (h : Nat) : safe d (bud (fork h)) := by
  have u := plain (d:=d) (by omega) (2*h+2)
  have v := plain (d:=d) (by omega) (4*h+3)
  exact ⟨Nat.le_trans (Nat.add_le_add u.2 v.2) p,u.1,v.1⟩

theorem narrow (p : 2≤d) (h i : Nat) : safe d (help h i) ∧ roots (help h i)=1 := by
  have v : safe d (bud (pairFork h)) := ⟨p,small p h,small p _⟩
  unfold help
  split
  · exact ⟨v,rfl⟩
  · exact ⟨⟨show 1≤d by omega,v⟩,rfl⟩

theorem fan_roots (r h : Nat) (x : Wood) (p : 1≤d) (s : safe d x) (a : roots x≤d) :
    safe d (fan h r x) ∧ roots (fan h r x)≤r+1 := by
  induction r generalizing h with
  | zero => exact ⟨(path_safe p s a _).1,Nat.le_refl 1⟩
  | succ r ih =>
    have u := plain p (2*h+1)
    have v := ih (h+(2*h+1))
    rw [fan]
    exact ⟨⟨u.1,v.1⟩,Nat.le_trans (Nat.add_le_add u.2 v.2) (by omega)⟩

theorem respects (r h i : Nat) (x : Wood) (s : safe (r+2) x) (a : roots x≤r+2) :
    safe (r+2) (shield r h i x) ∧ roots (shield r h i x)≤r+2 := by
  induction i generalizing h with
  | zero => exact ⟨s,a⟩
  | succ i ih =>
    have t := ih (budget h i r)
    have v := fan_roots r (h+mass (help h i)) _ (by omega) t.1 t.2
    have j := narrow (d:=r+2) (by omega) h i
    rw [shield]
    refine ⟨⟨?_,j.1,v.1⟩,show 1≤r+2 by omega⟩
    unfold gate
    rw [roots,j.2]
    have := v.2
    omega

end
end StoneValues.Thin.Wide
