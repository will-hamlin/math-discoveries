import Colored
import Ordinary

/-! A second rule allows *all* ordinary cuts. At five length residues
a player can exchange the marked row for a Nim pile smaller than 16. -/
namespace BluePins
open StarKayles

def offer (n : Nat) : Prop :=
  n%120=83 ∨ n%120=89 ∨ n%120=91 ∨ n%120=113 ∨ n%120=119

instance (n : Nat) : Decidable (offer n) := by unfold offer; infer_instance

theorem offer_period (n : Nat) : offer (n+120) ↔ offer n := by
  unfold offer; omega

theorem offer_iff (n : Nat) : offer n ↔ 83≤n ∧ blue (n-83) := by
  unfold offer blue; omega

def G (n : Nat) : Nat := if offer n then 16+F (n-83) else K n

def extra (n z : Nat) := offer n ∧ z<16
def exchange (n z : Nat) := extra n z ∨ Cuts All G n z

/-- Every ordinary option value can be obtained with a short left piece.
Swap the cuts if possible. Otherwise transfer a multiple of 12. -/
theorem short_prefix {n z : Nat} (h : Cuts All K n z) :
    ∃ i j d, i<83 ∧ (d=1 ∨ d=2) ∧ i+j+d=n ∧ (K i ^^^ K j)=z := by
  obtain ⟨i,j,d,_,hd,len,rfl⟩ := h
  by_cases a : i<83
  · exact ⟨i,j,d,a,hd,len,rfl⟩
  by_cases b : j<83
  · exact ⟨j,i,d,b,hd,by omega,Nat.xor_comm _ _⟩
  let t := 71+(i-71)%12
  refine ⟨t,i+j-t,d,by unfold t; omega,hd,by unfold t; omega,?_⟩
  have l : K t=K i := by unfold t; apply Fixed.path_eq <;> omega
  have r : K (i+j-t)=K j := by unfold t; apply Fixed.path_eq <;> omega
  rw [l,r]

theorem plain {n : Nat} (a : ¬offer n) : Mex (exchange n) (K n) := by
  constructor
  · rintro (⟨h,_⟩|⟨i,j,d,_,hd,len,e⟩)
    · exact a h
    by_cases h : offer i
    · rw [G,if_pos h,translate 1 _ _ (K_lt j)] at e
      have := K_lt n
      omega
    · rw [G,if_neg h] at e
      exact (ordinary n).1 ⟨i,j,d,trivial,hd,len,e⟩
  · intro z hz
    obtain ⟨i,j,d,u,hd,len,e⟩ := short_prefix ((ordinary n).2 z hz)
    have h : ¬offer i := by rw [offer_iff]; omega
    exact .inr ⟨i,j,d,trivial,hd,len,by rwa [G,if_neg h]⟩

theorem special {n : Nat} (a : offer n) : Mex (exchange n) (16+F (n-83)) := by
  have size := ((offer_iff n).mp a).1
  constructor
  · rintro (⟨_,h⟩|⟨i,j,d,_,hd,len,e⟩)
    · omega
    by_cases h : offer i
    · rw [G,if_pos h,translate 1 _ _ (K_lt j)] at e
      obtain ⟨le,col⟩ := (offer_iff i).mp h
      exact (colored (n-83)).1 ⟨i-83,j,d,col,hd,by omega,by omega⟩
    · rw [G,if_neg h] at e
      have := small (K_lt i) (K_lt j)
      omega
  · intro z hz
    by_cases l : z<16
    · exact .inl ⟨a,l⟩
    obtain ⟨i,j,d,u,hd,len,e⟩ := (colored (n-83)).2 (z-16) (by omega)
    have h : offer (83+i) := by rw [offer_iff,Nat.add_sub_cancel_left]; exact ⟨by omega,u⟩
    refine .inr ⟨83+i,j,d,trivial,hd,by omega,?_⟩
    rw [G,if_pos h,Nat.add_sub_cancel_left,translate 1 _ _ (K_lt j),e]
    omega

theorem traded (n : Nat) : Mex (exchange n) (G n) := by
  by_cases h : offer n
  · rw [G,if_pos h]
    exact special h
  · rw [G,if_neg h]
    exact plain h

end BluePins
