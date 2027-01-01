import Gap

/-! Two forbidden regions for losing boards. The first controls arbitrary near rectangles. The second controls the sum of the shorter rows. -/

namespace Chomp.Scale
open Finset
open scoped Classical
noncomputable section

variable {p q r g h s : ℕ}

theorem start_gap (a : Start p s) : 1663*s + 1579 ≤ 1662*p := by
  have := source_upper a
  have := starts_ceiling p
  omega

theorem diagonal_gap (n : ℕ) : 1663*n+1579 ≤ 1662*D n := by
  have := diagonal_floor n
  have := diagonal_gt n
  omega

theorem short_row (rq : r ≤ q) : 1663*r + 1579 ≤ 1662*f q r := by
  rcases rq.eq_or_lt with h | h
  · subst q
    exact diagonal_gap r
  obtain ⟨y,l⟩ := row_min_exists r
  obtain ⟨s,rs,a⟩ := (minimum_later l).1
  have := l.2 q h
  have := start_gap a
  omega

/-- For every legal losing board, both linear inequalities hold. -/
theorem two_corners (hp : 0 < p) (qp : q ≤ p) (rq : r ≤ q) (b : Losing p q r) :
    p+1579 ≤ 1663*(p-r) ∧ 832*p+r ≤ 832*(q+r)+874 := by
  have := (losing_iff hp qp rq).mp b
  have := short_row rq
  have := uniform_reach rq
  omega

theorem width_limit (hp : 0 < p) (qp : q ≤ p) (rq : r ≤ q) (b : Losing p q r)
    (l : p ≤ r+g) : p+1579 ≤ 1663*g := by
  have := (two_corners hp qp rq b).1
  omega

theorem bottom_limit (hp : 0 < p) (qp : q ≤ p) (rq : r ≤ q) (b : Losing p q r)
    (l : q+r ≤ p+h) : r ≤ 832*h+874 := by
  have := (two_corners hp qp rq b).2
  omega

/-- An exact finite search domain for any fixed deficit, allowing any middle row. -/
def fixedGap (g : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((range (1663*g+1)) ×ˢ ((range (1663*g+1)) ×ˢ range (1663*g+1))).filter
    (fun z => 0 < z.1 ∧ z.2.1 ≤ z.1 ∧ z.2.2 ≤ z.2.1 ∧
      z.1 ≤ z.2.2+g ∧ Losing z.1 z.2.1 z.2.2)

theorem fixed_gap_iff : (p,q,r) ∈ fixedGap g ↔
    0 < p ∧ q ≤ p ∧ r ≤ q ∧ p ≤ r+g ∧ Losing p q r := by
  simp only [fixedGap,mem_filter,mem_product,mem_range]
  refine ⟨fun h => h.2,fun h => ⟨?_,h⟩⟩
  obtain ⟨hp,qp,rq,l,b⟩ := h
  have := width_limit hp qp rq b l
  omega

/-- The two ratio estimates, stated together in one place. -/
theorem ratios (n : ℕ) :
    (2495*n+1621 ≤ 1663*D n ∧ 832*D n ≤ 1663*n+874) ∧
    (832*n ≤ 2495*A n+874 ∧ 1663*A n ≤ 831*n+42) :=
  ⟨⟨diagonal_floor n,diagonal_ceiling n⟩,starts_floor n,starts_ceiling n⟩

end
end Chomp.Scale
