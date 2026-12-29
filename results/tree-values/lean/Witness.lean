import Lower
import Puzzle
import Short

/-! Every nonnegative integer occurs as the first-turn value of a
tree in which every vertex is within distance two of the center. -/
namespace StoneValues.Trees
open Graph Node
noncomputable section

theorem zero_board : (tree 0 1).value=0 := by
  let o : Fin 1 := ⟨0,by decide⟩
  let a : Node 1 (stairs 0) := hub
  let b : Node 1 (stairs 0) := sun o
  have two (x : Node 1 (stairs 0)) : x=a ∨ x=b := by
    cases x with
    | hub => exact .inl rfl
    | sun i =>
      have e : i=o := Fin.ext (by have := o.isLt; omega)
      exact .inr (by subst i; rfl)
    | branch i | tip i _ => exact Fin.elim0 i
  have t : Double (tree 0 1) a b :=
    ⟨by simp [a,b],(simple _ _).1,(simple _ _).2,.inr rfl,
     fun x p q => False.elim (q ((two x).resolve_left p))⟩
  have e : size (Leaves (tree 0 1) a b)=0 :=
    zero.mpr (fun v k => k.2.1 ((two v).resolve_left k.1))
  have f : size (Leaves (tree 0 1) b a)=0 :=
    zero.mpr (fun v k => k.1 ((two v).resolve_left k.2.1))
  rw [t.outcome,e,f]
  rfl

theorem realization (k : Nat) :
    (tree k (k+1)).value=k ∧
    (∀ x, ¬tree k (k+1) x x) ∧
    (∀ x y, tree k (k+1) x y ↔ tree k (k+1) y x) ∧
    RadiusTwo (tree k (k+1)) hub ∧ Forest (tree k (k+1)) ∧
    (0<k → 2*size (fun _ : Node (k+1) (stairs k) => True)=(k+1)*(k+2)) := by
  refine ⟨?_,(simple _ _).1,(simple _ _).2,radius _ _,forest _ _,triangular k⟩
  cases k with
  | zero => exact zero_board
  | succ n => exact library (by omega) (by omega)

end
end StoneValues.Trees
