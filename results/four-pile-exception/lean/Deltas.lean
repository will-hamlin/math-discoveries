import Piles
import Layout

/-! Relate the shifts of a packed set to the actual labeled moves. -/
namespace PileCodes
open Classical
noncomputable section

variable {x y z : List Nat} {a b h k m n v : Nat}

variable {c d i j u t r s : Nat}

def Board (a b c d : Nat) := a<24 ∧ b<57 ∧ c<68 ∧ d<94

theorem delta_iff :
    (i,j,u,t)∈deltas ↔ i≤1 ∧ j≤1 ∧ u≤1 ∧ t≤1 ∧ 0<i+j+u+t := by
  constructor
  · intro p
    have all : deltas.all (fun (i,j,u,t) => decide
        (i≤1 ∧ j≤1 ∧ u≤1 ∧ t≤1 ∧ 0<i+j+u+t))=true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp all (i,j,u,t) p)
  · intro h
    rcases (show i=0 ∨ i=1 by omega) with rfl | rfl <;>
      rcases (show j=0 ∨ j=1 by omega) with rfl | rfl <;>
      rcases (show u=0 ∨ u=1 by omega) with rfl | rfl <;>
      rcases (show t=0 ∨ t=1 by omega) with rfl | rfl <;>
      first | decide | omega

theorem move_delta (e : (i,j,u,t)∈deltas) (l : i≤a) (f : j≤b)
    (m : u≤c) (n : t≤d) : Step [a,b,c,d] [a-i,b-j,c-u,d-t] := by
  have h := delta_iff.mp e
  have q : Pick [a,b,c,d] [a-i,b-j,c-u,d-t] := by
    simp only [pick_cons]
    exact ⟨⟨⟨⟨.inl rfl,by omega⟩,by omega⟩,by omega⟩,by omega⟩
  rcases q with w|w
  · simp at w; omega
  · exact w

theorem get_delta (p : Step [a,b,c,d] y) : ∃ i j u t,
    (i,j,u,t)∈deltas ∧ i≤a ∧ j≤b ∧ u≤c ∧ t≤d ∧ y=[a-i,b-j,c-u,d-t] := by
  have g := down p
  obtain ⟨e,x,rfl,h₁,l₁⟩ := pick_cases (.inr p)
  obtain ⟨f,y,rfl,h₂,l₂⟩ := pick_cases h₁
  obtain ⟨k,v,rfl,h₃,l₃⟩ := pick_cases h₂
  obtain ⟨m,z,rfl,h₄,l₄⟩ := pick_cases h₃
  rcases h₄ with rfl|h₄
  · simp only [List.sum_cons,List.sum_nil] at g
    refine ⟨a-e,b-f,c-k,d-m,delta_iff.mpr (by omega),by omega,by omega,by omega,by omega,?_⟩
    simp; omega
  · cases h₄

def Clean (s : Nat) := ∀ a b c d, InBox a b c d →
  s.testBit (addr a b c d)=true → Active a b c d

theorem shifted_iff (l : Clean s) (e : Board a b c d) :
    (shifted s).testBit (index a b c d)=true ↔
      ∃ i j u t, Step [a,b,c,d] [i,j,u,t] ∧ Board i j u t ∧
        s.testBit (index i j u t)=true := by
  unfold shifted
  rw [fan_bit]
  unfold Board at e
  constructor
  · rintro ⟨⟨i,j,u,t⟩,p,h,f⟩
    have g := delta_iff.mp p
    rw [show index a b c d-offset (i,j,u,t)=
        addr (a+1-i) (b+1-j) (c+1-u) (d+1-t) by
        simp only [index,offset,addr]; omega] at f
    have r := l _ _ _ _ (by unfold InBox; omega) f
    unfold Active at r
    refine ⟨a-i,b-j,c-u,d-t,move_delta p (by omega) (by omega) (by omega) (by omega),
      by unfold Board; omega,?_⟩
    unfold index
    rwa [show a-i+1=a+1-i by omega,show b-j+1=b+1-j by omega,
      show c-u+1=c+1-u by omega,show d-t+1=d+1-t by omega]
  · rintro ⟨i,j,u,t,p,_,f⟩
    obtain ⟨w,x,y,z,h,l₁,l₂,l₃,l₄,v⟩ := get_delta p
    simp only [List.cons.injEq] at v
    refine ⟨(w,x,y,z),h,by simp only [offset,index,addr]; omega,?_⟩
    rwa [show index a b c d-offset (w,x,y,z)=index i j u t by
      simp only [index,addr,offset]; omega]

end
end PileCodes
