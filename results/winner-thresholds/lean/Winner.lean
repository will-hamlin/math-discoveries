import Blocks

namespace Longest.Rules
open Move
variable {r : Rules} {x z N : Int}

theorem small_row (n₀ : 0 ≤ x) (n₁ : x < r.third)
    (q₀ : 0 ≤ z) (q₁ : z ≤ r.c) (bound : x+z*r.third < r.fourth) :
    r.W (row x 0 z 0) ↔ (x/r.base)%2 = 1 := by
  have v := r.rates
  have w := prices_low r
  let y := x / r.base
  let l := x % r.base
  have eq : l+y*r.base = x := Int.emod_add_ediv_mul _ _
  have lo : 0 ≤ y := Int.ediv_nonneg n₀ (by omega)
  have hp : y < r.c+1 := by
    apply Int.ediv_lt_of_lt_mul w.1
    have e : r.third = r.c*r.base+r.pay := rfl
    rw [Int.add_mul, Int.one_mul]
    omega
  have ll : 0 ≤ l := Int.emod_nonneg _ (by omega)
  have lh : l < r.base := Int.emod_lt_of_pos _ w.1
  have last : y = r.c → l < r.pay ∧ (z = r.c → l < r.fee2) := by
    intro same
    rw [same] at eq
    unfold third at n₁
    refine ⟨by omega,?_⟩
    intro full
    unfold fourth at bound
    rw [full] at bound
    omega
  have stop : ¬r.W (row l y z 0) := by
    apply refute
    intro m e
    have t := input e
    grind
  have a : (y.toNat : Int) = y := by omega
  have p := feed (r := r) (x := x) (y := 0) (z := z) (p := 0) y.toNat
    (by rw [a];omega) (by decide) (by omega) q₀ q₁ (by
      rw [a,Int.zero_add,show x-y*r.base = l by omega]
      exact iff_of_false stop (by decide))
  rwa [a,Int.zero_add] at p

def shortPrice (r : Rules) (N : Int) :=
  (N%r.third)/r.base + (N/r.third)*r.base

theorem below_fourth (n₀ : 0 ≤ N) (n₁ : N < r.fourth) :
    r.W (row N 0 0 0) ↔ r.shortPrice N % 2 = 1 := by
  have v := r.rates
  have w := prices_low r
  let y := N / r.third
  let x := N % r.third
  have lo : 0 ≤ y := Int.ediv_nonneg n₀ (by omega)
  have hi : y < r.base := Int.ediv_lt_of_lt_mul w.2.1 (by omega)
  have eq : x+y*r.third = N := Int.emod_add_ediv_mul _ _
  have pos : 0 ≤ x := Int.emod_nonneg _ (by omega)
  have lt : x < r.third := Int.emod_lt_of_pos _ w.2.1
  have h := small_row (r := r) pos lt lo (by omega) (by omega)
  have t : (y.toNat : Int) = y := by omega
  have g := blocks (r := r) (x := x) (z := 0) (p := x/r.base) y.toNat
    pos (by decide) (by omega) (by rwa [t,Int.zero_add])
  rw [t,eq] at g
  exact g

theorem from_fourth (h : r.fourth ≤ N) :
    r.W (row N 0 0 0) ↔ r.base%2 = 1 := by
  have v := r.rates
  have w := prices_low r
  have eq : r.fourth = r.c*r.third + r.c*r.base + r.fee2 := rfl
  let x := N-r.c*r.third
  have enough : r.fee2 ≤ x-r.c*r.base := by unfold x;omega
  have non := Int.mul_nonneg (show 0 ≤ r.c by omega) (show 0 ≤ r.base by omega)
  have t : (r.c.toNat : Int) = r.c := by omega
  have e := feed (r := r) (x := x) (y := 0) (z := r.c) (p := 1) r.c.toNat
    (by rw [t];omega) (by decide) (by omega) (by omega) (by omega)
    (by rw [t,Int.zero_add]; exact iff_of_true (third_ready enough) (by decide))
  have f := blocks (r := r) (x := x) (z := 0) (p := 1+r.c) r.c.toNat
    (by omega) (by decide) (by omega) (by rw [t,Int.zero_add]; rwa [t] at e)
  rw [t,show x+r.c*r.third = N by unfold x;omega] at f
  rw [f,show 1+r.c+r.c*r.base = r.base*r.base by unfold base;grind, Int.mul_emod]
  have opt : r.base%2=0 ∨ r.base%2=1 := by omega
  rcases opt with a|a <;> rw [a] <;> decide

theorem all_inputs (r : Rules) (n : Nat) :
    r.W (start n) ↔
      (if (n : Int) < r.fourth then r.shortPrice n else r.base)%2=1 := by
  have eq : start n = row n 0 0 0 := by
    funext u
    unfold start row dot
    grind
  rw [eq]
  split
  · next h => exact below_fourth (by omega) h
  · next h => exact from_fourth (by omega)

end Longest.Rules
