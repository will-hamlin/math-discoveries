import Classes

namespace Caps
set_option maxHeartbeats 1500000

def Quick (k : Nat) (x : Board) (r : Nat) : Prop :=
  ∀ y,move k x y → ∃ z,move k y z ∧ Cold k z ∧ ∀ t,Score k z t → t+2≤r
def Delay (k : Nat) (x : Board) (r : Nat) : Prop :=
  0<r → ∃ y,move k x y ∧ ∀ z,move k y z → ∀ t,Score k z t → r≤t+2

theorem score_cold {k t : Nat} {x : Board} (s : Score k x t) : Cold k x := by
  rcases s with ⟨a,_⟩|⟨b,_⟩|⟨c,_⟩
  · exact .inl a
  · exact .inr (.inl b)
  · exact .inr (.inr c)

theorem possible {k : Nat} (x : Board) (p : Cold k x) :
    ∃ r,Score k x r := by
  have a := caps x
  simp only [H,W,F] at a
  rcases p with p|p|p
  · by_cases l : E x≤k
    · exact ⟨x.sum,.inl ⟨p,.inl ⟨l,rfl⟩⟩⟩
    by_cases m : E x=k+1
    · exact ⟨x.sum+2-2*k,.inl ⟨p,.inr (.inl ⟨m,by omega⟩)⟩⟩
    exact ⟨x.sum-2,.inl ⟨p,.inr (.inr ⟨by omega,by omega⟩)⟩⟩
  · have h := p.1
    exact ⟨x.sum+1-k,.inr (.inl ⟨p,by omega⟩)⟩
  · by_cases e : E x=0
    · exact ⟨x.sum+4-O x,.inr (.inr ⟨p,.inl ⟨e,by omega⟩⟩)⟩
    exact ⟨x.sum+2-O x,.inr (.inr ⟨p,.inr ⟨by omega,by omega⟩⟩)⟩

theorem upperA {k r : Nat} (hk : 2≤k) (x : Board)
    (a : O x=0)
    (v : (E x≤k ∧ r=x.sum) ∨ (E x=k+1 ∧ r+2*k=x.sum+2) ∨
        (k+2≤E x ∧ r+2=x.sum)) : Quick k x r := by
  intro y m
  obtain ⟨s,b,c,d,j,n,l,u,q⟩ := desc m
  have := caps y
  simp only [Can,Net] at j n
  rcases v with v|v|v
  · obtain ⟨z,g,t,e,w⟩ := to_even y (by omega) (by omega : O y≤k)
    refine ⟨z,g,.inl t,?_⟩
    intro i k0
    simp only [Score,B,C] at k0
    omega
  · obtain ⟨z,g,t,w⟩ := to_B (k:=k) y (by unfold support;omega)
      (by omega) (by unfold F;omega) (by unfold F;omega)
    refine ⟨z,g,.inr (.inl t),?_⟩
    intro i k0
    simp only [Score,B,C,F] at k0 t w
    omega
  · obtain ⟨z,g,t,e,w⟩ := to_even y (by omega) (by omega : O y≤k)
    refine ⟨z,g,.inl t,?_⟩
    intro i k0
    simp only [Score,B,C] at k0
    omega

theorem upperB {k r : Nat} (hk : 2≤k) (x : Board)
    (p : B k x) (v : r+k=x.sum+1) : Quick k x r := by
  intro y m
  obtain ⟨s,b,c,d,j,n,l,u,q⟩ := desc m
  simp only [Can,Net,B] at j n p
  obtain ⟨z,g,t,e,w⟩ := to_even y (by omega) (by omega : O y≤k)
  refine ⟨z,g,.inl t,?_⟩
  intro i k0
  simp only [Score,B,C] at k0
  omega

theorem upperC {k r : Nat} (hk : 2≤k) (x : Board)
    (p : C k x) (v : (E x=0 ∧ r+O x=x.sum+4) ∨ (0<E x ∧ r+O x=x.sum+2)) :
    Quick k x r := by
  intro y m
  obtain ⟨s,b,c,d,j,n,l,u,q⟩ := desc m
  simp only [Can,Net,C,F] at j n p
  by_cases o : k+1≤support y
  · obtain ⟨z,g,t,w⟩ := to_B (k:=k) y o (by omega) (by unfold F;omega) (by unfold F;omega)
    refine ⟨z,g,.inr (.inl t),?_⟩
    intro i k0
    simp only [Score,B,C,F] at k0 t w
    omega
  · unfold support at o
    obtain ⟨z,g,t,e,w⟩ := to_even y (by omega) (by omega : O y≤k)
    refine ⟨z,g,.inl t,?_⟩
    intro i k0
    simp only [Score,B,C] at k0
    omega

theorem quick {k r : Nat} (hk : 2≤k) (x : Board) (s : Score k x r) :
    Quick k x r := by
  rcases s with ⟨p,v⟩|⟨p,v⟩|⟨p,v⟩
  · exact upperA hk x p v
  · exact upperB hk x p v
  · exact upperC hk x p v

end Caps
