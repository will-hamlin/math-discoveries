import Late

/-! An explicit uniform saving over the triangular bound, including its diagonal. -/

namespace Chomp.Scale
open Finset
open scoped Classical
noncomputable section

variable {n q m : ℕ}

theorem combine_square (nq : n ≤ q) (live : q < f q n) (hm : 2*m ≤ n+1) :
    6*(I m)^2 + 25*(m-3*I m)^2 ≤ 135*(n*loss n q) + 42*I m := by
  have a := square_early m
  have b := late_square hm
  have c := pool nq live
  have d := pairs_budget nq hm
  have e := spent_le nq (le_refl n)
  omega

theorem quadratic_estimate (x i d b : ℤ)
    (h : 6*i^2+25*d^2 ≤ 135*(x*b) + 42*i)
    (a : x ≤ 6*i+2*d) (l : 43 ≤ x) (bb : 0 ≤ b) : x ≤ 832*b+42 := by
  have e : 50*(x-21)^2 ≤ 50*(6*i+2*d-21)^2 := by
    nlinarith [mul_nonneg (show 0 ≤ 6*i+2*d-x by omega)
      (show 0 ≤ 6*i+2*d+x-42 by omega)]
  have t : 50*(x-21)^2 ≤ 77*(540*(x*b)+294) := by
    nlinarith [sq_nonneg (2*i-7-25*d)]
  by_contra bad
  have g : 832*b+43 ≤ x := by omega
  nlinarith [mul_nonneg (show 0 ≤ x by omega) bb,
    mul_le_mul_of_nonneg_left g (show 0 ≤ x by omega)]

theorem saving (nq : n ≤ q) : n ≤ 832*loss n q + 42 := by
  by_cases low : f q n ≤ q
  · unfold loss
    omega
  by_cases small : n ≤ 42
  · omega
  let m := (n+1)/2
  have h := combine_square nq (by omega) (show 2*m ≤ n+1 by unfold m; omega)
  have b : n ≤ 6*I m + 2*(m-3*I m) := by unfold m; omega
  have k := quadratic_estimate n (I m) (m-3*I m : ℕ) (loss n q)
    (by exact_mod_cast h) (by exact_mod_cast b) (by omega) (by omega)
  exact_mod_cast k

theorem uniform_reach (nq : n ≤ q) : 832*f q n + n ≤ 832*(q+n)+874 := by
  have e := saving nq
  have l := reach nq
  unfold loss at e
  omega

theorem diagonal_ceiling (n : ℕ) : 832*D n ≤ 1663*n+874 := by
  have := uniform_reach (le_refl n)
  unfold D
  omega

theorem many_diagonals (n : ℕ) : 832*n ≤ 1663*M n + 42 := by
  by_contra bad
  have sub : range (M n+1) ⊆ diagSet n := by
    intro i hi
    have := mem_range.mp hi
    have := diagonal_ceiling i
    exact mem_diagSet.mpr (by omega)
  have h := card_le_card sub
  rw [card_range] at h
  exact Nat.not_succ_le_self _ h

theorem starts_ceiling (n : ℕ) : 1663*A n ≤ 831*n+42 := by
  have := complement n
  have := many_diagonals n
  omega

theorem diagonal_floor (n : ℕ) : 2495*n+1621 ≤ 1663*D n := by
  have := row_floor n
  have := starts_ceiling n
  omega

theorem starts_floor (n : ℕ) : 832*n ≤ 2495*A n+874 := by
  have sub : diagSet n ⊆ range ((1663*n+874)/2495) := by
    intro i hi
    have := mem_diagSet.mp hi
    have := diagonal_floor i
    exact mem_range.mpr (by omega)
  have b := card_le_card sub
  rw [card_range] at b
  have a := complement n
  unfold M at a
  omega

end
end Chomp.Scale
