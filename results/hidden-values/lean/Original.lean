import FirstMove
import Value

/-! The two board values before and after changing FG to FGH. -/
namespace StoneValues.HiddenGame.Desk
open Classical Graph
noncomputable section
open Dot
variable {m t j : Nat}

theorem normal (m : Nat) : Peels (deck m m 0) (initial m) := by
  refine ⟨separate _ _ _,?_⟩
  intro y h
  obtain ⟨i,rfl⟩ := (hidden _ _ _ _).mp (core_in y h)
  exact absent i (by simp [cut]) h

theorem ordinary_count (m t j : Nat) :
    size ((deck m t j).Hidden (initial m))=m :=
  named Dot.bonus (fun _ _ b => Dot.bonus.inj b) (fun x => by rw [hidden]; simp [eq_comm])

theorem cards_left (m : Nat) : left (initial m)=2*m+1 := by
  have e : left (initial m)=size ((deck m m 0).Ready (initial m))+
      size ((deck m m 0).Hidden (initial m)) := by
    apply add (fun _ v => disjoint v)
    exact fun _ => ⟨ready_or_hidden,fun u => u.elim And.left And.left⟩
  rw [visible,ordinary_count] at e; omega

theorem opening_value (m : Nat) : (deck m m 0).score (initial m)=
    if m≤1 then 2*m+1 else 1+(m-2)%2 := by
  rw [jm (normal m),predicted,free,ordinary_count,cards_left m]
  unfold rating slot
  simp [tri,Nat.sub_sub]

theorem both_values :
    (deck 9 9 0).score (initial 9)=2 ∧ (deck 9 6 7).score (initial 9)=1 := by
  rw [opening_value]
  exact ⟨rfl,(same_value _ _ _).mp extra_H⟩

end
end StoneValues.HiddenGame.Desk
