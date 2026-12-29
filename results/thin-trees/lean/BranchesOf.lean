import Attach
import Shape

/-! Adding an arm preserves connectivity and the leaf test. -/
namespace StoneValues.Thin
open Classical Graph
noncomputable section

variable {V : Type} {k : Nat} {E : Graph V} {u : V}
variable {p q : SetOf V} {a b : Nat}

theorem add_tree (h : Tree E) (u : V) (k : Nat) : Tree (appendArm E u k) := by
  refine ⟨?_,?_,?_,?_⟩
  · rintro (x|i)
    · exact h.1 x
    · simp [appendArm]
  · rintro (x|i) (y|j)
    · exact h.2.1 x y
    · rfl
    · rfl
    · exact or_comm
  · rintro S ⟨y,a⟩ closed
    have around (i : Fin k) (b : S (.inr i)) : S (.inl u) := by
      induction t : k-i.val using Nat.strongRecOn generalizing i with
      | ind l ih =>
        by_cases w : i.val+1=k
        · exact closed _ _ b ⟨rfl,w⟩
        let j : Fin k := ⟨i.val+1,by omega⟩
        have v : S (.inr j) := closed _ _ b (Or.inl rfl)
        exact ih _ (by dsimp [j]; omega : k-j.val<l) j v rfl
    have anyOld : ∃ x, S (.inl x) := by
      cases y with
      | inl x => exact ⟨x,a⟩
      | inr i => exact ⟨u,around i a⟩
    have old (v) : S (.inl v) :=
      h.2.2.1 (fun x => S (.inl x)) anyOld (fun x z e f => closed _ _ e f) v
    rintro (x|i)
    · exact old x
    · induction t : k-i.val using Nat.strongRecOn generalizing i with
      | ind l ih =>
        by_cases w : i.val+1=k
        · exact closed _ _ (old u) ⟨rfl,w⟩
        let j : Fin k := ⟨i.val+1,by omega⟩
        have v := ih _ (by dsimp [j]; omega : k-j.val<l) j rfl
        exact closed _ _ v (Or.inr rfl)
  · rintro S ⟨y,a⟩
    by_cases arm : ∃ i, S (.inr i)
    · obtain ⟨i,b⟩ := arm
      have low (t : Fin k) (v : S (.inr t)) : ∃ j, S (.inr j) ∧ ∀ l, S (.inr l) → j≤l := by
        induction m : t.val using Nat.strongRecOn generalizing t with
        | ind s ih =>
          by_cases e : ∀ l, S (.inr l) → t≤l
          · exact ⟨t,v,e⟩
          apply byContradiction; intro no; apply e; intro l f
          apply byContradiction; intro z
          exact no (ih l.val (by omega) l f rfl)
      obtain ⟨j,r,w⟩ := low i b
      refine ⟨.inr j,r,?_⟩
      rintro (x|l) (z|p) d e v t
      · exact congrArg Sum.inl (v.1.trans t.1.symm)
      · have := w p e
        simp only [appendArm] at v t
        omega
      · have := w l d
        simp only [appendArm] at v t
        omega
      · have := w l d
        have := w p e
        simp only [appendArm] at v t
        exact congrArg Sum.inr (Fin.ext (by omega))
    · have absent (i) : ¬S (.inr i) := fun b => arm ⟨i,b⟩
      cases y with
      | inr i => exact (absent i a).elim
      | inl x =>
        obtain ⟨v,k,t⟩ := h.2.2.2 (fun z => S (.inl z)) ⟨x,a⟩
        refine ⟨.inl v,k,?_⟩
        rintro (r|i) (s|j) e l f g
        · exact congrArg Sum.inl (t _ _ e l f g)
        · exact (absent _ l).elim
        · exact (absent _ e).elim
        · exact (absent _ e).elim

end
end StoneValues.Thin
