import Cazenave.Question

/-! A list in [-1,1] that sums to zero has at most half its support
in positive mass, rounded down. Bound a weighted sum by shifting the
weights to the lower endpoint. -/
namespace RankBounds
open Finset
noncomputable section

variable {V : Type} [Fintype V]

def mass (a : V → ℝ) : ℝ := ∑ i, max (a i) 0

theorem mass_neg (a : V → ℝ) (hz : ∑ i, a i = 0) :
    mass (-a) = mass a := by
  have h (i : V) : max ((-a) i) 0 = max (a i) 0 - a i := by
    rw [Pi.neg_apply]
    rcases le_total 0 (a i) with e|e
    · rw [max_eq_right (neg_nonpos.mpr e),max_eq_left e,sub_self]
    · rw [max_eq_left (neg_nonneg.mpr e),max_eq_right e,zero_sub]
  simp only [mass,h,sum_sub_distrib,hz,sub_zero]

theorem mass_support (a : V → ℝ) (ha : ∀ i, |a i| ≤ 1) :
    mass a ≤ ((univ.filter fun i => 0 < a i).card : ℝ) := by
  calc
    _ ≤ ∑ i, if 0 < a i then (1:ℝ) else 0 := by
      refine sum_le_sum fun i _ => ?_
      split_ifs with h
      · exact max_le (abs_le.mp (ha i)).2 zero_le_one
      · exact max_le (le_of_not_gt h) le_rfl
    _ = _ := by rw [← sum_filter]; simp

theorem mass_bound (a : V → ℝ) (ha : ∀ i, |a i| ≤ 1) (hz : ∑ i, a i = 0)
    (q : ℕ) (hq : (univ.filter fun i => a i ≠ 0).card ≤ q) :
    mass a ≤ ((q / 2 : ℕ) : ℝ) := by
  classical
  let p := univ.filter fun i => 0 < a i
  let n := univ.filter fun i => 0 < (-a) i
  have dis : Disjoint p n := by
    rw [disjoint_left]
    intro i hi hj
    have h := (mem_filter.mp hi).2
    have g := (mem_filter.mp hj).2
    exact (neg_nonpos.mpr h.le).not_gt g
  have hc : p.card + n.card ≤ q := by
    rw [← card_union_of_disjoint dis]
    apply le_trans _ hq
    apply card_le_card
    intro i hi
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases mem_union.mp hi with h | h
    · exact (mem_filter.mp h).2.ne'
    · exact (neg_pos.mp (mem_filter.mp h).2).ne
  by_cases hp : p.card ≤ q / 2
  · exact (mass_support a ha).trans (Nat.cast_le.mpr hp)
  · have hn : n.card ≤ q / 2 := by omega
    rw [← mass_neg a hz]
    exact (mass_support (-a) (fun i => by simpa using ha i)).trans (Nat.cast_le.mpr hn)

theorem mass_weighted (a b : V → ℝ) (l u : ℝ) (hz : ∑ i, a i = 0)
    (hb : ∀ i, l ≤ b i ∧ b i ≤ u) :
    ∑ i, a i * b i ≤ mass a * (u - l) := by
  calc
    _ = ∑ i, a i * (b i - l) := by
      simp only [mul_sub,sum_sub_distrib,← sum_mul,hz,zero_mul,sub_zero]
    _ ≤ _ := by
      rw [mass,sum_mul]
      exact sum_le_sum fun i _ =>
        mul_le_mul (le_max_left _ _) (sub_le_sub (hb i).2 (le_refl l))
          (sub_nonneg.mpr (hb i).1) (le_max_right _ _)

end
end RankBounds
