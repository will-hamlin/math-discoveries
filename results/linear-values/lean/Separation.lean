import Thresholds
import LinearSize

/-! Large prescribed values are strictly cheaper with cycles, even with diameter at most two. -/
namespace StoneValues.Linear.Wood
open Classical Graph
noncomputable section

variable {V : Type} [Covered V]

def Forest (E : Graph V) := ∃ F : Roots V, E=F.edges

theorem total_scores (F : Roots V) (A : SetOf V) (l : Nat) :
    6*mass A (fun x => level (startsAt F.edges x) l)≤61*size A+order V := by
  have u : mass A (fun x => 6*level (startsAt F.edges x) l)≤
      mass A (fun x => 56+6*F.along A x+F.bill A x) :=
    mass_le (fun x _ => upper_level (F.rate A x) l)
  rw [mass_times,mass_add,mass_add,mass_times,mass_const] at u
  have := F.links A
  have := F.paid A
  omega

theorem lower_forest {G : Graph V} (a : Forest G) (l : Nat) :
    6*(l*G.value)+12≤61*G.value+order V+12*2^l := by
  obtain ⟨F,rfl⟩ := a
  obtain ⟨A,s⟩ := representatives F.edges
  have u := total_scores F A l
  have e := threshold_sum s l
  rw [s.1] at u e
  omega

theorem comparison {G : Graph V} (a : Forest G) (l : Nat) (h : 2^l≤G.value) :
    6*l*G.value+12≤73*G.value+order V := by
  rw [Nat.mul_assoc]
  have := lower_forest a l
  omega

theorem large {G : Graph V} (a : Forest G) (h : 2^64≤G.value) :
    311*G.value+12≤order V := by
  have u := comparison a 64 h; omega

theorem separation {k : Nat} (h : 2^64≤k) :
    ∃ (W : Type) (_ : Covered W) (G : Graph W) (o : W),
      Simple G ∧ Universal G o ∧ WithinTwo G ∧ G.value=k ∧
      order W≤310*k ∧ ¬Forest G ∧
      ∀ (V : Type) (_ : Covered V) (T : Graph V), Forest T → T.value=k →
        order W+k+12≤order V := by
  obtain ⟨W,c,G,o,s,u,v,y,_,m⟩ := band k (by omega)
  refine ⟨W,c,G,o,s,u,v,y,m,?_,?_⟩
  · intro e
    have f := large e (by omega)
    omega
  · intro V _ T f g
    have a := large f (by omega)
    omega

end
end StoneValues.Linear.Wood
