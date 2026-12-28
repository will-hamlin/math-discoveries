import Zykov.Columns
import Zykov.Two
import Zykov.Union

/-! The constructive half of the feasibility characterization. -/

namespace Zykov

/-- The order required by Question 6.3. -/
def target (n d : ℤ) := min (n/2) (n-d)

/-- The four numerical conditions, under 1 ≤ d < n and 1 ≤ a ≤ target. -/
structure Criteria (n d : ℤ) (a : ℕ) : Prop where
  parity : (n*d)%2 = 0
  cover : n ≤ (a : ℤ)*(d+1)
  two : a = 2 → n%2 ≠ 0 → 5*(n-d-1) ≤ 2*n
  short : 3 ≤ a → n = (a : ℤ)*(d+1)-1 → d = 2

/-- A pentagon and a-2 triangles. A triangle may contribute one or two
vertices to the selected set. The pentagon always contributes two. -/
theorem pentagon_triangles (a : ℕ) (ha : 2 ≤ a) {s : ℤ}
    (lo : (a : ℤ) ≤ s) (hi : s ≤ 2*(a : ℤ)-2) :
    realizes (Fin (3*a-1)) (Fin a) 2 s := by
  induction a,ha using Nat.le_induction generalizing s with
  | base =>
    apply two_parts (n := 5) _ (by decide)
    all_goals omega
  | succ a ha ih =>
    let p := min (s-1) (2*(a : ℤ)-2)
    have hp : (a : ℤ) ≤ p := by unfold p; omega
    have up : p ≤ 2*(a : ℤ)-2 := min_le_right _ _
    have tlo : 1 ≤ s-p := by unfold p; omega
    have thi : s-p ≤ 2 := by unfold p; omega
    have g := ih hp up
    have h := complete_graph (Fin 3) (d := 2) (by decide) tlo (by rw [Fintype.card_fin]; omega)
    have u := g.union h (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega)
    rw [show p+(s-p) = s by omega] at u
    exact u.relabel _ _ (by simp; omega) (by simp)

/-- The criteria suffice for a realization with the prescribed induced copy. -/
theorem sufficient (V : Type*) [Fintype V] {n d : ℤ} {a : ℕ}
    (nv : (Fintype.card V : ℤ) = n) (ha : 1 ≤ a)
    (norm : (a : ℤ) ≤ target n d) (h : Criteria n d a) :
    realizes V (Fin a) d (target n d) := by
  let s := target n d
  let t := n-s
  have hs : s = min (n/2) (n-d) := rfl
  change (a : ℤ) ≤ s at norm
  change realizes V (Fin a) d s
  have enough := h.cover
  by_cases one : a = 1
  · subst a
    simp at enough
    exact complete_graph V (by omega) (by omega) (by omega)
  by_cases two : a = 2
  · subst a
    simp only [Nat.cast_ofNat] at enough
    exact two_parts V nv (by omega) (by omega) (by omega) enough h.parity (h.two rfl)
  have many : 3 ≤ a := by omega
  by_cases special : n = (a : ℤ)*(d+1)-1
  · have e := h.short many special
    subst d
    have hi : s ≤ 2*(a : ℤ)-2 := by omega
    exact (pentagon_triangles a (by omega) norm hi).relabel V (Fin a)
      (by rw [Fintype.card_fin]; omega) rfl
  · apply columns V (Fin a) (t := t)
    · unfold t; omega
    · rw [Fintype.card_fin]; omega
    · rw [Fintype.card_fin]; exact norm
    · unfold t; omega
    · unfold t; omega
    · unfold t; omega
    · rw [nv]; exact h.parity
    · rw [Fintype.card_fin]; unfold t; omega
    · rw [Fintype.card_fin]; unfold t; omega

end Zykov
