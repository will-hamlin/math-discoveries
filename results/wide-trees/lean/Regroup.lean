import Wood

/-! Regrouping branches preserves all available moves. -/
namespace StoneValues.Thin.Wide
open Classical
noncomputable section

open Wood
variable {x y z a b c : Wood} {n h k : Nat}

theorem transport (R : Wood → Wood → Prop)
    (out : ∀ {x y a}, R x y → Step x a → ∃ b, Step y b ∧ R a b)
    (back : ∀ {x y b}, R x y → Step y b → ∃ a, Step x a ∧ R a b)
    (r : R x y) : g x=g y := by
  induction eq : mass x using Nat.strongRecOn generalizing x y with
  | ind l ih =>
    have v {a b} (m : Step x a) (e : R a b) : g a=g b := by
      have := shrinks m
      exact ih _ (by omega) e rfl
    apply Nat.le_antisymm
    · apply upper
      intro a m
      obtain ⟨b,p,t⟩ := out r m
      rw [v m t]
      exact diff p
    · apply upper
      intro b m
      obtain ⟨a,p,t⟩ := back r m
      rw [←v p t]
      exact diff p

inductive Shape : Wood → Wood → Prop
  | same (x y z : Wood) : Shape (x ⋄ (y ⋄ z)) (x ⋄ y ⋄ z)

theorem assoc (x y z : Wood) : g (x ⋄ (y ⋄ z))=g (x ⋄ y ⋄ z) := by
  refine transport Shape ?_ ?_ (.same x y z)
  · intro u v a t m; cases t
    cases m with
    | left l => exact ⟨_,.left (.left l),.same ..⟩
    | right r =>
      cases r with
      | left l => exact ⟨_,.left (.right l),.same ..⟩
      | right l => exact ⟨_,.right l,.same ..⟩
      | both l k => exact ⟨_,.both (.right l) k,.same ..⟩
    | both l r =>
      cases r with
      | left p => exact ⟨_,.left (.both l p),.same ..⟩
      | right p => exact ⟨_,.both (.left l) p,.same ..⟩
      | both p q => exact ⟨_,.both (.both l p) q,.same ..⟩
  · intro u v a t m; cases t
    cases m with
    | right l => exact ⟨_,.right (.right l),.same ..⟩
    | left r =>
      cases r with
      | left l => exact ⟨_,.left l,.same ..⟩
      | right l => exact ⟨_,.right (.left l),.same ..⟩
      | both l k => exact ⟨_,.both l (.left k),.same ..⟩
    | both l r =>
      cases l with
      | left p => exact ⟨_,.both p (.right r),.same ..⟩
      | right p => exact ⟨_,.right (.both p r),.same ..⟩
      | both p q => exact ⟨_,.both p (.both q r),.same ..⟩

theorem no_extra (x : Wood) : g (x ⋄ empty)=g x := by
  refine transport (fun a b => a=b ⋄ empty) ?_ ?_ rfl
  · intro a b w e m; subst a
    cases m with
    | left p => exact ⟨_,p,rfl⟩
    | right p => cases p
    | both _ p => cases p
  · intro a b w e m; subst a
    exact ⟨_,.left m,rfl⟩

end
end StoneValues.Thin.Wide
