import Check

/-! A word of three-bit columns. After joining the two ends, the old
last column supplies the left neighbor of the first column and the old
first column supplies the right neighbor of the last column. -/
open Chain
namespace Circular

def back : Nat → List Nat → Nat
  | p, [] => p
  | _, x::xs => back x xs

theorem back_cons (x : Nat) (xs : List Nat) (p : Nat) : back p (x::xs) = back x xs := rfl

def cuts : Nat → List Nat → Nat
  | _, [] => 0
  | p, x::xs => gap p x + cuts x xs

def Valid (xs : List Nat) :=
  xs.headD 0 ≠ 0 ∧ (∀ x ∈ xs, x < 8) ∧ cuts (back 0 xs) xs ≤ 1

/-- A legal update including the option to leave everything alone. -/
def Update (r : Nat) : Nat → List Nat → List Nat → Prop
  | _, [], [] => True
  | p, x::xs, y::ys =>
    y < 8 ∧ sub x y ∧ sub (need graph p x y) (xs.headD r) ∧ Update r x xs ys
  | _, _, _ => False

/-- Inspect individual cells. A new bit must have an old neighbor one
column to either side or in its column according to the given graph. -/
def Neighbors (r : Nat) : Nat → List Nat → List Nat → Prop
  | _, [], [] => True
  | p, x::xs, y::ys =>
    y < 8 ∧ (∀ i, has x i → has y i) ∧
      (∀ i, has y i → ¬has x i →
        has p i ∨ has (xs.headD r) i ∨ ∃ j, has x j ∧ edge graph j i) ∧
      Neighbors r x xs ys
  | _, _, _ => False

theorem vertex_rule {r : Nat} {p : Nat} {xs ys : List Nat} :
    Update r p xs ys ↔ Neighbors r p xs ys := by
  induction xs generalizing p ys with
  | nil => cases ys <;> simp [Update,Neighbors]
  | cons x xs ih =>
    cases ys with
    | nil => exact Iff.rfl
    | cons y ys =>
      rw [Update,Neighbors,need_iff]
      simp only [subset,cover,hor,near_iff,ih]
      grind

theorem smaller {r : Nat} {p : Nat} {xs ys : List Nat} (h : Update r p xs ys) :
    vacancies graph ys ≤ vacancies graph xs ∧
      (xs ≠ ys → vacancies graph ys < vacancies graph xs) := by
  induction xs generalizing p ys with
  | nil => cases ys <;> simp_all [Update]
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨hy,subxy,_,tail⟩ := h
      change y < size graph at hy
      obtain ⟨hle,hlt⟩ := ih tail
      have hx := subxy.le
      rw [vacancies,vacancies]
      refine ⟨by omega,?_⟩
      intro hn
      by_cases he : x = y
      · have := hlt (fun e => hn (by rw [he,e]))
        omega
      · omega


/-- A move adds one or more stones. Both seams use the old word. -/
def Turn (xs ys : List Nat) : Prop := Update (xs.headD 0) (back 0 xs) xs ys ∧ xs ≠ ys

theorem rules (xs ys : List Nat) :
    Turn xs ys ↔ Neighbors (xs.headD 0) (back 0 xs) xs ys ∧ xs ≠ ys := by
  rw [Turn,vertex_rule]

def Loss (xs : List Nat) : Prop :=
  ∀ ys, Turn xs ys → ¬ Loss ys
termination_by vacancies graph xs
decreasing_by
  have h : Turn xs ys := by assumption
  exact (smaller h.1).2 h.2

end Circular
