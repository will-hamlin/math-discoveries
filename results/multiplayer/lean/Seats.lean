import Reduction
namespace Longest.Rules
open Move
variable {r : Rules} {p i j x y z : Int}

def span (r : Rules) := if r.c = 1 then r.base+r.fee2 else 2*r.base

theorem span_bounds (r : Rules) :
    r.base ≤ r.span ∧ r.span ≤ 2*r.base ∧ r.span ≤ r.c*r.base+r.fee2 := by
  have h := r.rates
  unfold span
  split
  · next a => rw [a,Int.one_mul]; omega
  · have t := Int.mul_le_mul_of_nonneg_right (show 2 ≤ r.c by omega)
      (show 0 ≤ r.base by omega)
    omega

theorem inside_span (g : r.c+2 ≤ p) (l : 0 ≤ x) (hi : x < r.span)
    (q : 0 ≤ z) (k : z ≤ r.c) (i₁ : 0 ≤ i) (i₂ : i < p) :
    r.Force p (row x 0 z 0) i ↔ (x<r.base ∧ i=p-1) ∨ (r.base≤x ∧ i=0) := by
  have h := r.rates
  have w := r.span_bounds
  rw [under g l q k (by omega) i₁ i₂]
  by_cases u : x < r.base
  · rw [show x/r.base = 0 by
      apply (Int.ediv_eq_iff_of_pos (by omega)).mpr
      rw [Int.zero_mul];omega]
    unfold behind
    split <;> omega
  · rw [show x/r.base = 1 by
      apply (Int.ediv_eq_iff_of_pos (by omega)).mpr
      rw [Int.one_mul];omega]
    unfold behind
    split <;> omega

theorem past_span (g : r.c+2 ≤ p) (l : r.span ≤ x) (q : 0 < z) (k : z ≤ r.c)
    (u : r.Force p (row x 0 z 0) i) (s : i=0 ∨ i=p-1) :
    i=p-1 ∧ p=r.c+2 ∧ z<r.c ∧ r.third ≤ x ∧
      r.Force p (row (x-r.third) 0 (z+1) 0) 0 := by
  have h := r.rates
  by_cases c : r.c = 1
  · rw [span,if_pos c] at l
    have ind := u.index (by omega)
    have eq : z = r.c := by omega
    subst z
    have t : r.c*r.base=r.base := by rw [c,Int.one_mul]
    have y := (advance g ind.1 ind.2 (by omega) (by omega) (by omega)).mp u
    have := only_pivot (by omega) (by omega) y
    unfold behind at this
    split at this <;> omega
  rw [span,if_neg c] at l
  exact beyond g (by omega) l (by omega) k u s

theorem next_mover (g : r.c+2 ≤ p) (l : 0 ≤ x) (q : 0 < z) (k : z ≤ r.c) :
    r.Force p (row x 0 z 0) 0 ↔ r.base ≤ x ∧ x < r.span := by
  have h := r.rates
  by_cases f : x < r.span
  · rw [inside_span g l f (by omega) k (by decide) (by omega)]
    omega
  · constructor
    · intro u; have := past_span g (by omega) q k u (Or.inl rfl);omega
    · omega

def returns (r : Rules) (p x : Int) : Prop :=
  2 ≤ r.c ∧ p = r.c+2 ∧ r.third+r.base ≤ x ∧ x < r.third+2*r.base

theorem previous_mover (g : r.c+2 ≤ p) (l : 0 ≤ x) :
    r.Force p (row x 0 1 0) (p-1) ↔ x < r.base ∨ r.returns p x := by
  have h := r.rates
  have w := r.span_bounds
  have t := r.size_facts
  by_cases f : x < r.span
  · rw [inside_span g l f (by decide) r.hc (by omega) (by omega)]
    unfold returns
    omega
  · constructor
    · intro u
      obtain ⟨_,ep,c,s,v⟩ := past_span g (by omega) (by decide) r.hc u (Or.inr rfl)
      have y := (next_mover g (by omega) (by decide) (by omega)).mp v
      rw [span,if_neg (by omega)] at y
      right
      unfold returns
      omega
    · intro a
      unfold returns at a
      rw [long_block g (by omega) (by decide) (by omega)]
      refine Or.inr ⟨by omega,?_⟩
      rw [next_mover g (by omega) (by decide) (by omega),span,if_neg (by omega)]
      omega

end Longest.Rules
