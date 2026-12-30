import Stem
import Regroup

/-! Equality through a cutoff propagates across steps and fixed side branches. -/
namespace StoneValues.Thin.Wide
open Classical
noncomputable section

open Wood
variable {x y z a b c : Wood} {n h k : Nat}

def Same (h k : Nat) (u v : Wood) :=
  ∀ x, mass x≤h → ∀ i, i<k → (g (x ⋄ u)=i ↔ g (x ⋄ v)=i)

theorem low_move (p : ∀ i, i<k →
    ((∃ z, Step x z ∧ g z=i) ↔ (∃ z, Step y z ∧ g z=i))) :
    ∀ i, i<k → (g x=i ↔ g y=i) := by
  intro i u
  by_cases b : g x=g y
  · rw [b]
  by_cases l : g x<g y
  · have v : k≤g x := Nat.le_of_not_gt (fun r => (law x).1 ((p _ r).mpr (option l)))
    omega
  have v : k≤g y := Nat.le_of_not_gt (fun r => (law y).1 ((p _ r).mp (option (by omega))))
  omega

theorem advance (a : Same h k y z) : Same h k (bud y) (bud z) := by
  intro x s
  induction eq : mass x using Nat.strongRecOn generalizing x with
  | ind l ih =>
    apply low_move
    intro i r
    constructor
    · rintro ⟨w,m,t⟩
      cases m with
      | left u =>
        have d := shrinks u
        exact ⟨_,.left u,(ih _ (Nat.lt_of_lt_of_eq d eq) _ (by omega) rfl i r).mp t⟩
      | right u => cases u; exact ⟨_,.right .take,(a x s i r).mp t⟩
      | both u v =>
        cases v
        have d := shrinks u
        exact ⟨_,.both u .take,(a _ (Nat.le_trans (Nat.le_of_lt d) s) i r).mp t⟩
    · rintro ⟨w,m,t⟩
      cases m with
      | left u =>
        have d := shrinks u
        exact ⟨_,.left u,(ih _ (Nat.lt_of_lt_of_eq d eq) _ (by omega) rfl i r).mpr t⟩
      | right u => cases u; exact ⟨_,.right .take,(a x s i r).mpr t⟩
      | both u v =>
        cases v
        have d := shrinks u
        exact ⟨_,.both u .take,(a _ (Nat.le_trans (Nat.le_of_lt d) s) i r).mpr t⟩

theorem before (n : Nat) (a : Same h k y z) : Same h k (path n y) (path n z) := by
  induction n with
  | zero => exact a
  | succ n ih => exact advance ih

theorem beside (p : Same (h+mass x) k y z) : Same h k (x ⋄ y) (x ⋄ z) := by
  intro u b i t
  rw [assoc,assoc]
  exact p (u ⋄ x) (Nat.add_le_add_right b _) i t

theorem apart (p : Same h k y z) (v : ∀ x, mass x≤h →
    (g (x ⋄ y)<k ∨ n≤g (x ⋄ y)) ∧ (g (x ⋄ z)<k ∨ n≤g (x ⋄ z))) :
    Same h n y z := by
  intro x s i t
  by_cases b : i<k
  · exact p x s i b
  have := v x s
  omega

end
end StoneValues.Thin.Wide
