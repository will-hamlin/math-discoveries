import Std

/-! A proof by subdivision on an integer box. A leaf test may use any
method as long as a separate soundness lemma justifies it on its entire box.
Only the search needs to choose good splits. -/
namespace IntegerBoxes

variable {I : Type} [DecidableEq I]

abbrev Box (I : Type) := I → Nat × Nat

def Contains (B : Box I) (x : I → Nat) := ∀ i, (B i).1 ≤ x i ∧ x i ≤ (B i).2

def left (B : Box I) (i : I) (k : Nat) : Box I :=
  fun j => if j = i then ((B j).1, min k (B j).2) else B j

def right (B : Box I) (i : I) (k : Nat) : Box I :=
  fun j => if j = i then (max (k+1) (B j).1,(B j).2) else B j

inductive Tree (I : Type)
  | leaf
  | cut (axis : I) (last : Nat) (lo hi : Tree I)

def check (test : Box I → Bool) (B : Box I) : Tree I → Bool
  | .leaf => test B
  | .cut i k a b => check test (left B i k) a && check test (right B i k) b

theorem split {B : Box I} {x : I → Nat} (h : Contains B x) (i : I) (k : Nat) :
    Contains (left B i k) x ∨ Contains (right B i k) x := by
  by_cases hi : x i ≤ k
  · left
    intro j
    by_cases e : j=i
    · subst j
      simp only [left,if_true]
      have := h i
      omega
    · simpa only [left,if_neg e] using h j
  · right
    intro j
    by_cases e : j=i
    · subst j
      simp only [right,if_true]
      have := h i
      omega
    · simpa only [right,if_neg e] using h j

theorem sound {test : Box I → Bool} {P : (I → Nat) → Prop}
    (passes : ∀ B x, Contains B x → test B = true → P x)
    {B : Box I} {x : I → Nat} (hx : Contains B x) {tree : Tree I}
    (ok : check test B tree = true) : P x := by
  induction tree generalizing B with
  | leaf => exact passes B x hx ok
  | cut i k a b ih₁ ih₂ =>
    rw [check,Bool.and_eq_true] at ok
    rcases split hx i k with h|h
    · exact ih₁ h ok.1
    · exact ih₂ h ok.2

end IntegerBoxes
