import Quick
namespace Caps
set_option maxHeartbeats 1500000

theorem lowerA {k r : Nat} (hk : 2≤k) (x : Board) (g : Zone k x)
    (a : O x=0)
    (v : (E x≤k ∧ r=x.sum) ∨ (E x=k+1 ∧ r+2*k=x.sum+2) ∨
        (k+2≤E x ∧ r+2=x.sum)) : Delay k x r := by
  intro pos
  have h := caps x
  simp only [Zone,H,W,F] at g
  rcases v with v|v|v
  · let b := min 1 (E x-V x)
    obtain ⟨y,m,t,u⟩ := build (k:=k) x 0 b 0 (1-b)
      (by unfold Can b;omega) (by unfold b;omega) (by unfold b;omega)
    refine ⟨y,m,?_⟩
    intro z l i p
    obtain ⟨a',b',c',d',e,f,d,r',s⟩ := desc l
    simp only [Net,Can,Score,B,C,F] at t e f p
    unfold b at *
    omega
  · obtain ⟨y,m,t,u⟩ := build (k:=k) x 0 1 0 0
      (by unfold Can;omega) (by omega) (by omega)
    refine ⟨y,m,?_⟩
    intro z l i p
    obtain ⟨a',b',c',d',e,f,d,r',s⟩ := desc l
    simp only [Net,Can,Score,B,C,F] at t e f p
    omega
  · let b := if E x=k+2 then 2 else 1
    have w : (E x=k+2 ∧ b=2) ∨ (k+3≤E x ∧ b=1) := by unfold b;split <;> omega
    obtain ⟨y,m,t,u⟩ := build (k:=k) x 0 b 0 0
      (by unfold Can;omega) (by omega) (by omega)
    refine ⟨y,m,?_⟩
    intro z l i p
    obtain ⟨a',b',c',d',e,f,d,r',s⟩ := desc l
    simp only [Net,Can,Score,B,C,F] at t e f p
    omega

theorem lowerB {k r : Nat} (hk : 2≤k) (x : Board) (g : Zone k x)
    (p : B k x) (v : r+k=x.sum+1) : Delay k x r := by
  intro _
  have h := caps x
  simp only [Zone,H,W,B,F] at g p
  obtain ⟨y,m,t,u⟩ := build (k:=k) x 1 0 0 0
    (by unfold Can;omega) (by omega) (by omega)
  refine ⟨y,m,?_⟩
  intro z l i w
  obtain ⟨a',b',c',d',e,f,d,r',s⟩ := desc l
  simp only [Net,Can,Score,B,C,F] at t e f w
  omega

theorem lowerC {k r : Nat} (hk : 2≤k) (x : Board)
    (p : C k x) (v : (E x=0 ∧ r+O x=x.sum+4) ∨ (0<E x ∧ r+O x=x.sum+2)) :
    Delay k x r := by
  intro _
  have h := caps x
  simp only [C,F] at p
  obtain ⟨y,m,t,u⟩ := build (k:=k) x k 0 0 0
    (by unfold Can;omega) (by omega) (by omega)
  refine ⟨y,m,?_⟩
  intro z l i w
  obtain ⟨a',b',c',d',e,f,d,r',s⟩ := desc l
  simp only [Net,Can,Score,B,C,F] at t e f w
  omega

theorem delay {k r : Nat} (hk : 2≤k) (x : Board) (g : Zone k x) (s : Score k x r) :
    Delay k x r := by
  rcases s with ⟨p,v⟩|⟨p,v⟩|⟨p,v⟩
  · exact lowerA hk x g p v
  · exact lowerB hk x g p v
  · exact lowerC hk x p v

end Caps
