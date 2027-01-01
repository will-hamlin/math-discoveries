import Transfer
namespace Longest.Rules
open Move
variable {r : Rules} {x y z p : Int}

theorem prices_low (r : Rules) :
    0 < r.base ∧ 0 < r.third ∧
    r.c*r.third ≤ r.fourth ∧ r.fourth ≤ r.base*r.third := by
  have v := r.rates
  have a := Int.mul_nonneg (show 0 ≤ r.c by omega) (show 0 ≤ r.base by omega)
  have t : r.third = r.c*r.base+r.pay := rfl
  have e : r.base*r.third = r.c*r.third+r.third := by
    rw [base, Int.add_mul,Int.one_mul]
  unfold fourth
  omega

/-- Before the next block, paid unit steps are forced. -/
theorem feed (m : Nat) (l : (m : Int)*r.base ≤ x) (p₁ : 0 ≤ y)
    (p₂ : y+(m : Int) ≤ r.c) (q₁ : 0 ≤ z) (q₂ : z ≤ r.c)
    (tail : r.W (row (x-(m : Int)*r.base) (y+(m : Int)) z 0) ↔ p%2 = 1) :
    r.W (row x y z 0) ↔ (p+(m : Int))%2 = 1 := by
  induction m generalizing x y with
  | zero => simpa using tail
  | succ m ih =>
    have v := r.rates
    have paid := Int.mul_nonneg (show (0 : Int) ≤ m by omega) (show 0 ≤ r.base by omega)
    rw [Int.natCast_succ, Int.add_mul, Int.one_mul] at l
    have en : r.Enabled (row x y z 0) (split 0) := root (by omega) p₁ q₁ (by decide)
    have all : ∀ n, r.Enabled (row x y z 0) n → n = split 0 := by
      intro n e
      have low : y < r.c := by omega
      have b := input e
      grind
    rw [only0 en all, ih (by omega) (by omega) (by omega)]
    · omega
    · rw [Int.natCast_succ, Int.add_mul, Int.one_mul] at tail
      rw [show x-r.base-(m : Int)*r.base = x-((m : Int)*r.base+r.base) by omega,
        show y+1+(m : Int) = y+((m : Int)+1) by omega]
      exact tail

theorem blocks (m : Nat) (l : 0 ≤ x) (q : 0 ≤ z) (hi : z+(m : Int) ≤ r.c)
    (endgame : r.W (row x 0 (z+(m : Int)) 0) ↔ p%2 = 1) :
    r.W (row (x+(m : Int)*r.third) 0 z 0) ↔ (p+(m : Int)*r.base)%2 = 1 := by
  induction m generalizing z with
  | zero => simpa using endgame
  | succ m ih =>
    have v := r.rates
    have h := prices_low r
    have paid := Int.mul_nonneg (show (0 : Int) ≤ m by omega) (show 0 ≤ r.third by omega)
    rw [Int.natCast_succ, Int.add_mul, Int.one_mul,Int.add_mul,Int.one_mul]
    have tail := ih (z := z+1) (by omega) (by omega) (by
      rw [show z+1+(m : Int) = z+((m+1 : Nat) : Int) by omega]
      exact endgame)
    let n := x + ((m : Int)*r.third + r.third)
    have en : r.pay ≤ n - r.c*r.base := by
      have e : r.third = r.c*r.base + r.pay := rfl
      unfold n; omega
    have next : r.W (row (n-r.c*r.base) r.c z 0) ↔
        (p+(m : Int)*r.base + 1)%2 = 1 := by
      rw [transfer en q (by omega)]
      have e : r.third = r.c*r.base + r.pay := rfl
      rw [show n-r.c*r.base-r.pay = x+(m : Int)*r.third by unfold n;omega,tail]
      omega
    have up : (r.c.toNat : Int) = r.c := by omega
    have t := feed (r := r) (x := n) (y := 0) (z := z) (p := p+(m : Int)*r.base+1)
      r.c.toNat (by rw [up];omega) (by decide) (by omega) q (by omega)
      (by rw [up,Int.zero_add];exact next)
    change r.W (row n 0 z 0) ↔ _
    rw [t]
    omega

end Longest.Rules
