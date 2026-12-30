import Ports

/-! An opening of every requested value, uniformly under arbitrary continuation. -/
namespace StoneValues.Thin.Wide
open Classical
noncomputable section

open Wood
variable {x y z a b c : Wood} {n h k : Nat}

variable {i r : Nat}

theorem bit (x t : Wood) (p : k/2=g x) (s : mass x<n) :
    ∃ j, (j=n ∨ j=n+1) ∧ g (x ⋄ path j t)=k := by
  have d := consecutive x t n s
  by_cases b : g (x ⋄ path n t)=k
  · exact ⟨n,.inl rfl,b⟩
  exact ⟨n+1,.inr rfl,by omega⟩

theorem digits (i k : Nat) (p : k<2^i) :
    ∃ x, g x=k ∧ roots x≤i ∧ safe 1 x := by
  induction i generalizing k with
  | zero =>
    rw [Nat.pow_zero] at p
    exact ⟨empty,nil_g.trans (by omega),Nat.le_refl _,trivial⟩
  | succ i ih =>
    rw [Nat.pow_succ] at p
    obtain ⟨x,b,v,t⟩ := ih (k/2) (by omega)
    obtain ⟨j,_,a⟩ := bit x empty b.symm (Nat.lt_succ_self _)
    have m := plain (Nat.le_refl 1) j
    exact ⟨x ⋄ arm j,a,Nat.add_le_add v m.2,t,m.1⟩

def allowance (x : Wood) := 2*mass x+3

def openingAt (r i : Nat) (x : Wood) (n : Nat) (t : Wood) :=
  x ⋄ path n (shield r (allowance x) i t)

def Site (r i k : Nat) (x : Wood) (n : Nat) :=
  roots x≤r+2 ∧ safe 1 x ∧ mass x<n ∧ n≤mass x+2 ∧
  ∀ t, g (openingAt r i x n t)=k

theorem design (r i k : Nat) (p : i≤4) (u : k<i*blockSize r) :
    ∃ x n, Site r i k x n := by
  have b : k/2<2^(r+2) := by
    have d := Nat.mul_le_mul_right (blockSize r) p
    have e : 2^(r+2)=blockSize r*2 := Nat.pow_succ _ _
    omega
  obtain ⟨x,l,v,t⟩ := digits (r+2) (k/2) b
  obtain ⟨n,a,y⟩ := bit x (shield r (allowance x) i empty) l.symm (Nat.lt_succ_self _)
  refine ⟨x,n,v,t,by omega,by omega,?_⟩
  intro z
  have s := before n (protected_scores r (allowance x) i p empty z)
  exact (s x (by unfold allowance; omega) k u).mp y

theorem all_scores (r k : Nat) (p : k<2^(r+3)) :
    ∃ x n, Site r 4 k x n := by
  apply design r 4 k (by decide)
  rw [show 2^(r+3)=blockSize r*2*2 by
    rw [Nat.pow_succ,Nat.pow_succ]; rfl] at p
  omega

theorem degree (p : Site r i k x n) (s : safe (r+2) y) (a : roots y≤r+2) :
    safe (r+2) (openingAt r i x n y) ∧ roots (openingAt r i x n y)≤r+3 := by
  obtain ⟨b,t,m,_,_⟩ := p
  have v := respects r (allowance x) i y s a
  have d := path_safe (by omega) v.1 v.2 n
  refine ⟨⟨stable (by omega) t,d.1⟩,?_⟩
  cases n with
  | zero => omega
  | succ n => change roots x + 1≤r+3; omega

end
end StoneValues.Thin.Wide
