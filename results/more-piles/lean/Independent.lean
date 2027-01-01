import Finite

namespace Caps.Check
open Pass Seven.Clock
set_option maxHeartbeats 1600000

theorem plus_two {p g : Nat → Prop} {r : Nat} (h : Rule p r)
    (ne : ∃ j,p j) (t : ∀ j, g j ↔ ∃ k,p k ∧ k+2=j) : Rule g (r+2) := by
  obtain ⟨k,z,rk⟩ := chosen h ne
  constructor
  · intro _
    exact ⟨_,(t _).mpr ⟨k,z.1,rfl⟩,by omega⟩
  · intro e j m
    obtain ⟨i,l,rfl⟩ := (t _).mp m
    have := h.delay (by omega) i l
    omega
  · intro e j m b
    obtain ⟨i,l,rfl⟩ := (t _).mp m
    have := h.hurry (by omega) i l (by omega)
    omega

def Shift (k : Nat) (x : Board) (p q : Nat) :=
  L k (p::(q+2)::x)=L k (p::q::x)+2

theorem step {k : Nat} (hk : 1≤k) (x : Board) (p q : Nat) (hq : 1≤q)
    (ih : ∀ z ∈ children k x p q,Shift k z.1 z.2.1 z.2.2) : Shift k x p q := by
  have ne : ∃ j, ∃ z ∈ children k x p q, valueAt k z=j := by
    exact ⟨_,_,child_iff.mpr ⟨_,0,0,1,idle x,by omega,by omega,by omega,by omega,
      by omega,by omega,rfl⟩,rfl⟩
  apply rule_eq (moves k _ _ _)
  apply plus_two (moves k x p q) ne
  intro j
  constructor
  · rintro ⟨z,h,rfl⟩
    obtain ⟨y,t,a,b,g,l,u,r,v,f,e,rfl⟩ := child_iff.mp h
    have m : (canon y,p-a,q-b) ∈ children k x p q :=
      child_iff.mpr ⟨_,_,a,b,g,l,u,r,by omega,f,e,rfl⟩
    have w := ih _ m
    unfold Shift at w
    rw [show q+2-b=q-b+2 by omega]
    exact ⟨_,⟨_,m,rfl⟩,w.symm⟩
  · rintro ⟨j,⟨z,h,rfl⟩,rfl⟩
    obtain ⟨y,t,a,b,g,l,u,r,v,f,e,rfl⟩ := child_iff.mp h
    have m : (canon y,p-a,q+2-b) ∈ children k x p (q+2) :=
      child_iff.mpr ⟨_,_,a,b,g,l,u,r,by omega,f,e,rfl⟩
    refine ⟨_,m,?_⟩
    rw [show q+2-b=q-b+2 by omega]
    exact ih _ h

theorem two_free {k : Nat} (hk : 1≤k)
    (base : ∀ (x : Board) (p : Nat),x.sum≤2*k → p≤5 → Shift k x p 3)
    (x : Board) (p q : Nat) (s : x.sum≤2*k) (hq : 3≤q) : Shift k x p q := by
  induction e : x.sum+p+q using Nat.strongRecOn generalizing x p q with
  | ind r ih =>
    have lift (a b : Nat) (h : 4≤b) (m : x.sum+a+b≤r) : Shift k x a b := by
      apply step hk x a b (by omega)
      intro z hz
      obtain ⟨y,t,u,v,f,i,j,l,o,lo,hi,rfl⟩ := child_iff.mp hz
      have g := f.sum;have c := canon_size y
      exact ih _ (show (canon y).sum+(a-u)+(b-v)<r by omega)
        (canon y) (a-u) (b-v) (by omega) (by omega) rfl
    by_cases l : 4≤q
    · exact lift p q l (by omega)
    have h : q=3 := by omega
    subst q
    by_cases u : p≤5
    · exact base x p s u
    obtain ⟨i,rfl⟩ : ∃ i,p=i+2 := ⟨p-2,by omega⟩
    have a := lift 3 i (by omega) (by omega)
    have b := lift 5 i (by omega) (by omega)
    have c := ih (x.sum+i+3) (by omega) x i 3 s (by omega) rfl
    unfold Shift at *
    change L k ((i+2)::5::x)=_
    rw [perm k (.swap 5 (i+2) x),b,perm k (.swap i 5 x),c,
        perm k (.swap 3 (i+2) x),a,perm k (.swap i 3 x)]

end Caps.Check
