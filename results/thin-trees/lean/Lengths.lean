import Translate

/-! Counts at the hub and the value after appending a new arm. -/
namespace StoneValues.Thin
open Classical Graph
noncomputable section

variable {V : Type} {k : Nat} {E : Graph V} {u : V}
variable {p q : SetOf V} {a b : Nat}

variable [Covered V]

theorem split_left (p : SetOf V) (k : Nat) : left (marked p k k)=left p+k := by
  let f := @Sum.inl V (Fin k)
  let g := @Sum.inr V (Fin k)
  have y : size (fun z => ∃ x, vacant p x ∧ f x=z)=left p := by
    have n : ((elems (vacant p)).map f).Nodup := by
      apply List.pairwise_map.mpr
      exact (clean _).imp (fun {a b} e t => e (Sum.inl.inj t))
    rw [same n (by intro x; simp),List.length_map]
    rfl
  have z : size (fun b => ∃ i : Fin k, g i=b)=k := named g (fun _ _ v => Sum.inr.inj v)
    (fun _ => Iff.rfl)
  refine Eq.trans ?_ ((congrArg (fun n => n+_) y).trans (congrArg (Nat.add (left p)) z))
  apply add
  · rintro b ⟨x,_,rfl⟩ ⟨i,h⟩; cases h
  · rintro (x|j)
    · simp [f,g,vacant,marked]
    · simp [f,g,vacant,marked,Nat.not_le.mpr j.isLt]

theorem split_ready (E : Graph V) (u : V) (w : 0<k) :
    size ((appendArm E u k).Ready (single (.inl u)))=size (E.Ready (single u))+1 := by
  let f := @Sum.inl V (Fin k)
  let old := E.Ready (single u)
  let P : SetOf (Sum V (Fin k)) := fun b => ∃ x, old x ∧ f x=b
  let j : Fin k := ⟨k-1,by omega⟩
  have n : ((elems old).map f).Nodup := by
    apply List.pairwise_map.mpr
    exact (clean _).imp (fun {a b} e t => e (Sum.inl.inj t))
  have y : size P=size old := by
    rw [same n (by intro x; simp [P]),List.length_map]
    rfl
  have e : (appendArm E u k).Ready (marked (single u) k k)=
      fun b => P b ∨ b=Sum.inr j := by
    funext b; apply propext
    cases b with
    | inl x =>
      rw [inside_ready (h:=show single u u from rfl)]
      simp [P,f,old]
    | inr i =>
      rw [tip_ready (h:=show single u u from rfl) (Nat.le_refl _)]
      simp only [P,f,reduceCtorEq,and_false,exists_false,false_or,Sum.inr.injEq,Fin.ext_iff,j]
      omega
  rw [←initial_arm k u,e,plus _ (by simp [P,f]),y]

theorem tree_start {h : Nat} (l : left (single u)=h)
    (t : E.score (single u)=h) :
    (appendArm E u (h+1)).score (single (.inl u))=2*h+1 := by
  have y : (arena E).height (single u)=h := l
  have a : (arena E).number (single u)=(arena E).height (single u) :=
    (prior E _).trans (t.trans y.symm)
  have r := ((arena E).full _ a).2
  rw [y] at r
  rw [←initial_arm,attached (show single u u from rfl) (Nat.le_refl _)]
  exact r

end
end StoneValues.Thin
