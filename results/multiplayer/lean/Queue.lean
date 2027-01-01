import Force
namespace Longest.Rules
open Move
variable {r : Rules} {p i j x y z : Int}

theorem queue (m : Nat) (g : 3 ≤ p) (lo : 0 ≤ i) (hi : i < p) (h : (m : Int) < p)
    (l : (m : Int)*r.base ≤ x) (p₁ : 0 ≤ y) (p₂ : y+(m : Int) ≤ r.c)
    (q₁ : 0 ≤ z) (q₂ : z ≤ r.c) :
    r.Force p (row x y z 0) i ↔
      r.Force p (row (x-(m : Int)*r.base) (y+(m : Int)) z 0) (behind p i m) := by
  induction m generalizing x y i with
  | zero => simp [behind, Int.not_lt.mpr lo]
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
    rw [single g lo hi en (step0 _ _ _ _ _) all,
        ih (by unfold behind;split <;> omega) (by unfold behind;split <;> omega)
          (by omega) (by omega) (by omega) (by omega)]
    rw [Int.natCast_succ, Int.add_mul, Int.one_mul,
        show x-r.base-(m : Int)*r.base = x-((m : Int)*r.base+r.base) by omega,
        show y+1+(m : Int) = y+((m : Int)+1) by omega,
        show behind p (behind p i 1) m = behind p i ((m : Int)+1) by
          unfold behind; grind]

theorem advance (g : r.c+2 ≤ p) (lo : 0 ≤ i) (hi : i < p)
    (l : r.c*r.base ≤ x) (q₁ : 0 ≤ z) (q₂ : z ≤ r.c) :
    r.Force p (row x 0 z 0) i ↔
      r.Force p (row (x-r.c*r.base) r.c z 0) (behind p i r.c) := by
  have := r.rates
  have e : (r.c.toNat : Int) = r.c := by omega
  have t := queue (r := r) r.c.toNat (by omega) lo hi (by omega)
    (by rwa [e]) (Int.le_refl 0) (by omega) q₁ q₂
  rwa [e,Int.zero_add] at t

theorem direct (l : r.pay ≤ x) (q : 0 ≤ z) :
    r.Enabled (row x r.c z 0) (combine 1) ∧
    r.step (row x r.c z 0) (combine 1) = row (x-r.pay) 0 (z+1) 0 :=
  ⟨firstC l (Int.le_refl _) q, by rw [step1,Int.sub_self]⟩

theorem fork_limit (g : 3 ≤ p) (u : r.Force p (row x r.c z 0) i)
    (l : r.base ≤ x) (q : 0 ≤ z) : i = 0 ∨ i = 1 := by
  have := r.rates
  by_cases a : i = 0
  · exact Or.inl a
  by_cases b : i = 1
  · exact Or.inr b
  obtain ⟨e,eq⟩ := direct (r := r) (x := x) (by omega) q
  have v := u.after a e eq
  have t := u.after a (root l (by omega) q (by decide)) (step0 _ _ _ _ _)
  have w : r.Force p (row (x-r.pay) 0 (z+1) 0) (i-1-1) := by
    apply t.after (by omega) (midS (by omega) (by omega) q)
    rw [mid_step];congr 1 <;> omega
  have := Force.unique g v w
  omega

end Longest.Rules
