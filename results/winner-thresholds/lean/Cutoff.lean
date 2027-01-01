import Winner

namespace Longest.Rules
variable {r : Rules} {N : Int}

def threshold (r : Rules) := if r.k = 1 then r.fourth-r.base else r.fourth

theorem cutoff_formula (r : Rules) :
    r.threshold = if r.k = 1 then r.base^3-3*r.base+1
      else if r.k = 2 then r.base^3-1 else r.base^3 := by
  unfold threshold fourth third fee2 pay base
  grind

theorem square (r : Rules) : (r.base * r.base)%2 = r.base%2 := by
  rw [Int.mul_emod]
  have d : r.base%2=0 ∨ r.base%2=1 := by omega
  rcases d with h|h <;> rw [h] <;> decide

theorem short_block (q p : Int) (lo : q*r.third ≤ N) (hi : N < q*r.third + r.third)
    (a : p*r.base ≤ N-q*r.third) (b : N-q*r.third < p*r.base+r.base) :
    r.shortPrice N = p+q*r.base := by
  have h := prices_low r
  have e := (Int.ediv_eq_iff_of_pos h.2.1).mpr ⟨lo,hi⟩
  have v := Int.emod_add_ediv_mul N r.third
  rw [e] at v
  unfold shortPrice
  rw [e,show N%r.third = N-q*r.third by omega,
     (Int.ediv_eq_iff_of_pos h.1).mpr ⟨a,b⟩]

theorem short_tail (h : r.threshold ≤ N) (l : N < r.fourth) :
    r.shortPrice N = r.base*r.base-2 := by
  have v := r.rates
  have w := prices_low r
  unfold threshold at h
  split at h
  · next e =>
    have none : r.fee2 = 0 := if_pos e
    have t : r.third = r.c*r.base+r.pay := rfl
    have p := Int.mul_le_mul_of_nonneg_right r.hc (show 0 ≤ r.base by omega)
    rw [Int.one_mul] at p
    unfold fourth at h l
    have eq : r.base*r.base-2 = r.c-1+r.c*r.base := by unfold base;grind
    rw [eq]
    apply short_block <;> (try simp only [Int.sub_mul, Int.one_mul]) <;> omega
  · omega

theorem always (h : r.threshold ≤ N) : r.W (row N 0 0 0) ↔ r.base%2=1 := by
  by_cases t : r.fourth ≤ N
  · exact from_fourth t
  · rw [below_fourth _ (by omega),short_tail h (by omega)]
    · have := square r;omega
    · have := prices_low r
      have v := r.rates
      have a := Int.mul_le_mul_of_nonneg_right r.hc (show 0 ≤ r.third by omega)
      rw [Int.one_mul] at a
      have s := Int.mul_le_mul_of_nonneg_right r.hc (show 0 ≤ r.base by omega)
      rw [Int.one_mul] at s
      unfold threshold fourth at h
      split at h <;> omega

theorem threshold_pos (r : Rules) : 1 ≤ r.threshold := by
  have w := prices_low r
  have v := r.rates
  have a := Int.mul_le_mul_of_nonneg_right r.hc (show 0 ≤ r.third by omega)
  have b := Int.mul_le_mul_of_nonneg_right r.hc (show 0 ≤ r.base by omega)
  rw [Int.one_mul] at a b
  unfold threshold fourth
  split <;> omega

theorem last_failure (r : Rules) : r.shortPrice (r.threshold-1) % 2 ≠ r.base%2 := by
  have v := r.rates
  have w := prices_low r
  have t : r.third = r.c*r.base+r.pay := rfl
  have h : r.fourth = r.c*r.third+r.c*r.base+r.fee2 := rfl
  have sq := square r
  unfold threshold
  split
  · next e =>
    have zero : r.fee2 = 0 := if_pos e
    by_cases small : r.c = 1
    · unfold shortPrice fourth third fee2 pay base
      rw [small,if_pos e,if_pos e]
      decide
    have p := Int.mul_le_mul_of_nonneg_right (show 2 ≤ r.c by omega)
      (show 0 ≤ r.base by omega)
    have eq : r.shortPrice (r.fourth-r.base-1) = r.c-2+r.c*r.base := by
      apply short_block <;> (try simp only [Int.sub_mul]) <;> omega
    rw [eq,show r.c-2+r.c*r.base = r.base*r.base-3 by unfold base;grind]
    omega
  · next e =>
    have pos : 1 ≤ r.fee2 := by unfold fee2;rw [if_neg e];split <;> omega
    have p := Int.mul_nonneg (show 0 ≤ r.c by omega) (show 0 ≤ r.base by omega)
    have eq : r.shortPrice (r.fourth-1) = r.c+r.c*r.base := by
      apply short_block <;> omega
    rw [eq,show r.c+r.c*r.base = r.base*r.base-1 by unfold base;grind]
    omega

end Longest.Rules
