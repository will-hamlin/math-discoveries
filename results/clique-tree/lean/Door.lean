import SimplePaths

/-! Moving a single door between eight rooms. Number A through H by 0 through 7.
A path A--F has two extra leaves, G at C, and H at either D or E. -/
namespace Rooms
noncomputable section
variable {n m : Nat} {E : Graph n} {r : Fin n}

def Values (E : Graph n) (m : Nat) (f : Fin n → Fin n → Nat) : Prop :=
  ∀ v p, E v p ∨ v = p →
    f v p ≤ m ∧
    (∀ w, E v w → w ≠ p → 0 < f w v → f v p < f w v) ∧
    (f v p = m ∨ ∃ w, E v w ∧ w ≠ p ∧ f w v = f v p + 1)

theorem from_values (T : Rooting E r) {f : Fin n → Fin n → Nat} (hf : Values E m f)
    (v : Fin n) : T.score m v = f v (T.parent v) := by
  have ih (w) (_h : T.Child v w) : T.score m w = f w v := by
    rw [from_values T hf w,_h.2]
  have ok : E v (T.parent v) ∨ v = T.parent v := by
    by_cases h : v = r
    · right; rw [h,T.fixed]
    · exact Or.inl (T.parent_edge h)
  obtain ⟨h1,h2,h3⟩ := hf v _ ok
  apply Nat.le_antisymm
  · rcases h3 with he | ⟨w,he,hn,hu⟩
    · rw [he]
      exact T.score_le m v
    · have hw : T.Child v w := T.is_child.mpr ⟨he,hn⟩
      rw [← ih w hw] at hu
      have hh := (T.le_score.mp (Nat.le_refl (T.score m v))).2 w hw (by omega)
      omega
  · refine T.le_score.mpr ⟨h1,?_⟩
    intro w hw
    rw [ih w hw]
    exact h2 w (T.is_child.mp hw).1 (T.is_child.mp hw).2
termination_by T.height v
decreasing_by exact T.lower _h

namespace Door
abbrev V := Fin 8

def up (moved : Bool) (v : V) : V :=
  if v = 7 then (if moved then 4 else 3) else if v = 6 then 2
  else ⟨v.val-1,by omega⟩

def linked (moved : Bool) (v w : V) : Prop :=
  (v ≠ 0 ∧ up moved v = w) ∨ (w ≠ 0 ∧ up moved w = v)

def tree (moved : Bool) : Rooting (linked moved) 0 where
  parent := up moved
  height := fun v => 8 - v.val
  fixed := by cases moved <;> decide
  rises := by cases moved <;> decide
  links := fun _ _ => Iff.rfl

/-- Sent scores. Unused pairs in the table may be filled arbitrarily. -/
def f (moved : Bool) (v p : V) : Nat :=
  if v = 0 ∨ v = 6 then 2
  else if v = 1 then (if p = 2 then 1 else 0)
  else if v = 2 then (if p = 1 then 1 else 0)
  else if v = 3 then (if p = 4 then (if moved then 2 else 1) else 0)
  else if v = 4 then (if moved ∨ p = 3 then 1 else 0)
  else if moved ∧ p = v then 0 else 2

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
theorem table (moved : Bool) : Values (linked moved) 2 (f moved) := by
  cases moved <;> unfold Values linked <;> decide

theorem puzzle (moved : Bool) (v : V) (i : Fin 2) :
    Losing (linked moved) (start v i) ↔ moved = true ∧ v = 4 := by
  let T := (tree moved).reroot v
  rw [T.opening,from_values T (table moved),T.fixed]
  have eq : ∀ b x, f b x x = 1 ↔ b = true ∧ x = 4 := by decide
  exact eq moved v

end Door
end
end Rooms
