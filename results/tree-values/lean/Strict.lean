import Quiet
import Packing

/-! The free-site lower bound is attained exactly when every move
using any other vertex leaves a strictly larger value. -/
namespace StoneValues.Graph
open Classical
noncomputable section
variable {V : Type} [Covered V] {p q : SetOf V} {E : Graph V}

theorem exceeds (a : SetOf V) (f : sub a (E.Free p)) (m : E.Move p q)
    (other : ¬sub (fresh p q) a) (low : E.score q≤size a) : size a<E.score p := by
  induction eq : size a using Nat.strongRecOn generalizing p a with
  | ind n ih =>
    have lower := close f
    by_cases same : E.score q=n
    · have := changes m; omega
    have hit : ∃ x, a x ∧ q x := by
      apply byContradiction
      intro no
      have keepAll : sub a (E.Free q) := by
        intro x t
        exact keep m.1 (f _ t) (fun d => no ⟨x,t,d⟩)
      have := close keepAll
      omega
    obtain ⟨x,t,d⟩ := hit
    let b := fun v => a v ∧ v≠x
    let r := take p (single x)
    have ready : sub (single x) (E.Ready p) := by
      intro v v'
      exact (show v=x from v') ▸ (f _ t).1
    have s : E.Move p r := can ready ⟨x,rfl⟩
    have new : E.Move r q := by
      refine ⟨fun v u => u.elim (m.1 v) (fun h => (show v=x from h) ▸ d),?_,?_⟩
      · intro h
        apply other
        rintro v ⟨z,w⟩
        have e : v=x := (show r v from h.symm ▸ z).resolve_left w
        exact e ▸ t
      · intro v u z
        exact stay s.1 (m.2.2 v u (fun h => z (.inl h))) z
    have y : ¬sub (fresh r q) b := by
      intro e
      apply other
      rintro v ⟨z,w⟩
      by_cases k : v=x
      · exact k ▸ t
      · exact (e v ⟨z,fun z => z.elim w k⟩).1
    have bound : size a=size b+1 := by
      have u : a=fun v => b v ∨ v=x := by
        funext v
        by_cases h : v=x
        · subst v; simp [t]
        · simp [b,h]
      exact (congrArg size u).trans (plus x (fun u => u.2 rfl))
    have h : sub b (E.Free r) :=
      fun v w => keep s.1 (f v w.1) (fun h => h.elim (f v w.1).1.1 w.2)
    have e := ih (size b) (by omega) b h new y (by omega) rfl
    have lt := remove_free s (fun v u =>
      (show v=x from u.1.resolve_left u.2) ▸ f x t)
    omega

theorem exact_free (p a : SetOf V) (f : sub a (E.Free p)) :
    E.score p=size a ↔ ∀ q, E.Move p q → ¬sub (fresh p q) a → size a<E.score q := by
  constructor
  · intro e q m out
    apply Nat.lt_of_not_ge
    intro low
    have := exceeds a f m out low
    omega
  · exact quiet _ _ _ f

end
end StoneValues.Graph
