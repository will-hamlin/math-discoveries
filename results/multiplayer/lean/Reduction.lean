import Pivot
namespace Longest.Rules
open Move
variable {r : Rules} {p i j x y z : Int}

theorem size_facts (r : Rules) :
    r.base ≤ r.c*r.base ∧ r.third = r.c*r.base+r.pay ∧
    2*r.base ≤ r.c*r.base + r.base := by
  have := r.rates
  have t := Int.mul_le_mul_of_nonneg_right r.hc (show 0 ≤ r.base by omega)
  rw [Int.one_mul] at t
  unfold third
  omega

theorem long_block (g : r.c+2 ≤ p) (l : r.third ≤ x) (q : 0 ≤ z) (k : z < r.c) :
    r.Force p (row x 0 z 0) i ↔
      (i=r.c ∧ r.Force p (row (x-r.third) 0 (z+1) 0) (p-1)) ∨
      (i=r.c+1 ∧ r.Force p (row (x-r.third) 0 (z+1) 0) 0) := by
  have h := r.rates
  have w := r.size_facts
  by_cases ind : 0 ≤ i ∧ i < p
  · rw [advance g ind.1 ind.2 (by omega) q (by omega),
      two_choices (by omega) (by omega) q k,
      show x-r.c*r.base-r.pay = x-r.third by omega]
    unfold behind
    grind
  · constructor
    · intro u; exact False.elim (ind (u.index (by omega)))
    · intro e; exfalso;rcases e with a|a <;> omega

theorem under (g : r.c+2 ≤ p) (l : 0 ≤ x) (q : 0 ≤ z) (k : z ≤ r.c)
    (fine : (z < r.c ∧ x < r.third) ∨ x < r.c*r.base+r.fee2)
    (i₁ : 0 ≤ i) (i₂ : i < p) :
    r.Force p (row x 0 z 0) i ↔ behind p i (x/r.base) = p-1 := by
  have h := r.rates
  have w := r.size_facts
  have b : 0 < r.base := by omega
  have hi : x/r.base ≤ r.c := by
    have uu := (Int.ediv_lt_iff_lt_mul b).mpr (show x < (r.c+1)*r.base by
      rw [Int.add_mul,Int.one_mul];omega)
    omega
  have lo := Int.ediv_nonneg l (show 0 ≤ r.base by omega)
  have paid := Int.ediv_mul_le x (show r.base ≠ 0 by omega)
  have e : ((x/r.base).toNat : Int) = x/r.base := by omega
  have rem := Int.emod_lt_of_pos x b
  have eq := Int.emod_add_ediv_mul x r.base
  have f := queue (r := r) (x/r.base).toNat (by omega) i₁ i₂ (by omega)
    (x := x) (by rwa [e]) (Int.le_refl 0) (by omega) q k
  rw [e,Int.zero_add] at f
  have closed : r.Force p (row (x-x/r.base*r.base) (x/r.base) z 0) (p-1) := by
    apply Force.done
    intro m a
    have t := input a
    by_cases u : x/r.base = r.c
    · rw [u] at t
      grind
    · grind
  rw [f]
  exact ⟨fun u => Force.unique (by omega) u closed, fun d => d.symm ▸ closed⟩

theorem beyond (g : r.c+2 ≤ p) (c : 2 ≤ r.c)
    (l : 2*r.base ≤ x) (q : 0 ≤ z) (k : z ≤ r.c)
    (u : r.Force p (row x 0 z 0) i) (s : i=0 ∨ i=p-1) :
    i=p-1 ∧ p=r.c+2 ∧ z<r.c ∧ r.third ≤ x ∧
      r.Force p (row (x-r.third) 0 (z+1) 0) 0 := by
  have h := r.rates
  have w := r.size_facts
  have ind := u.index (by omega)
  by_cases a : z=r.c ∧ r.c*r.base+r.fee2 ≤ x
  · obtain ⟨rfl,e⟩ := a
    have y := (advance g ind.1 ind.2 (by omega) q (by omega)).mp u
    have := only_pivot (by omega) (by omega) y
    unfold behind at this
    split at this <;> omega
  by_cases b : r.third ≤ x
  · have v := (long_block g b q (by omega)).mp u
    rcases v with v|v
    · omega
    · exact ⟨by omega,by omega,by omega,b,v.2⟩
  have t := (under g (by omega) q k (by omega) ind.1 ind.2).mp u
  have low := (Int.le_ediv_iff_mul_le (show 0 < r.base by omega)).mpr l
  have hi := (Int.ediv_lt_iff_lt_mul (show 0 < r.base by omega)).mpr
    (show x < (r.c+1)*r.base by rw [Int.add_mul,Int.one_mul];omega)
  unfold behind at t
  split at t <;> omega

end Longest.Rules
