import Module
import Words

/-! Place copies of codewords in a larger set of dots and cut them to any requested sizes. -/
namespace StoneValues.Linear
open Classical Graph
noncomputable section

variable {q t b c : Nat} {w : Words q t}

def extend (u : q*(c*t)≤b) (x : Fin (q*(c*t))) : Fin b := ⟨x.val,by omega⟩

def code (w : Words q t) (u : q*(c*t)≤b) (i : Fin t) (x : Fin (c*t)) : Fin b :=
  extend u (cell (w.atRow i (row x)) x)

theorem code_equal {u : q*(c*t)≤b} {i j : Fin t} {x y : Fin (c*t)}
    (e : code w u i x=code w u j y) :
    x=y ∧ w.atRow i (row x)=w.atRow j (row y) := by
  have a : cell (w.atRow i (row x)) x=cell (w.atRow j (row y)) y :=
    Fin.ext (congrArg (@Fin.val b) e)
  have f := congrArg row a
  have g := congrArg block a
  rw [cell_row,cell_row] at f
  rw [cell_block,cell_block] at g
  exact ⟨f,g⟩

def slots (w : Words q t) (u : q*(c*t)≤b) (i : Fin t) :=
  push (code w u i) (fun _ => True)

theorem all_slots (w : Words q t) (u : q*(c*t)≤b) (i : Fin t) :
    size (slots w u i)=c*t := by
  unfold slots
  exact (push_eq (fun _ _ e => (code_equal e).1) _).trans (order_fin _)

theorem never_both (w : Words q t) (u : q*(c*t)≤b)
    {i j : Fin t} (l : i.val=0) (r : j.val=1) {v : Fin b}
    (a : slots w u i v) (h : slots w u j v) : False := by
  obtain ⟨x,_,rfl⟩ := a
  obtain ⟨y,_,e⟩ := h
  obtain ⟨z,f⟩ := code_equal e.symm
  subst y
  exact w.apart i j l r _ f

theorem coincide {i j : Fin t} (w : Words q t) (u : q*(c*t)≤b) (n : i≠j) :
    q*size (meet (slots w u i) (slots w u j))≤c*t := by
  let good := fun x : Fin (c*t) => agree w.atRow i j (row x)
  have a : size good≤c*size (agree w.atRow i j) :=
    fields row block (fun _ t => t) (fun x y _ _ => grid x y)
  have l : sub (meet (slots w u i) (slots w u j)) (push (code w u i) good) := by
    rintro _ ⟨⟨x,_,rfl⟩,⟨y,_,e⟩⟩
    obtain ⟨z,f⟩ := code_equal e.symm
    subst y
    exact ⟨x,f,rfl⟩
  have h := monotone l
  rw [push_eq (fun _ _ e => (code_equal e).1)] at h
  apply Nat.le_trans (Nat.mul_le_mul_left q (Nat.le_trans h a))
  rw [←Nat.mul_assoc,Nat.mul_comm q c,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (w.bound i j n)

theorem masks (w : Words q t) (u : q*(c*t)≤b) (a : 2≤t) (s : Fin t → Nat)
    (upper : ∀ i, s i≤c*t) :
    ∃ H : Fin t → SetOf (Fin b), (∀ i, size (H i)=s i) ∧
      (∀ x, ∃ i, ¬H i x) ∧ ∀ i j, i≠j → q*size (meet (H i) (H j))≤c*t := by
  have h (i : Fin t) : ∃ P, sub P (slots w u i) ∧ size P=s i :=
    pick (by rw [all_slots]; exact upper i)
  let P := fun i => choose (h i)
  have l (i : Fin t) : sub (P i) (slots w u i) ∧ size (P i)=s i := choose_spec (h i)
  refine ⟨P,fun i => (l i).2,?_,?_⟩
  · intro x
    let i : Fin t := ⟨0,by omega⟩
    let j : Fin t := ⟨1,by omega⟩
    by_cases z : P i x
    · exact ⟨j,fun d => never_both w u (i:=i) (j:=j) rfl rfl ((l i).1 x z) ((l j).1 x d)⟩
    · exact ⟨i,z⟩
  · intro i j e
    apply Nat.le_trans _ (coincide w u e)
    exact Nat.mul_le_mul_left _ (monotone (fun x f => ⟨(l i).1 x f.1,(l j).1 x f.2⟩))

end
end StoneValues.Linear
