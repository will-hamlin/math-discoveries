import Queue
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Order.Interval.Finset.Nat

/-! Landau's function and an elementary estimate using distinct cycle lengths. -/
namespace Mex
open Finset
open scoped Classical
noncomputable section
variable {n m : ℕ}

def landau (n : ℕ) := (univ : Finset (Equiv.Perm (Fin n))).sup orderOf

theorem order_bound (σ : Equiv.Perm (Fin m)) : orderOf σ ≤ landau m :=
  le_sup (f := orderOf) (mem_univ σ)

theorem landau_pos (m : ℕ) : 0 < landau m :=
  lt_of_lt_of_le (orderOf_pos (1 : Equiv.Perm (Fin m))) (order_bound _)

theorem square_bound (S : Finset ℕ) (h : ∀ i ∈ S, 0 < i) :
    S.card*S.card ≤ 2*∑ i ∈ S, i := by
  induction S using Finset.strongInductionOn
  · rename_i S ih
    by_cases b : S.Nonempty
    · let j := S.max' b
      have js : j ∈ S := S.max'_mem b
      have small := ih (S.erase j) (erase_ssubset js)
        (fun i hi => h i (mem_of_mem_erase hi))
      have sub : S ⊆ Icc 1 j := fun i hi => mem_Icc.mpr ⟨h _ hi,le_max' S _ hi⟩
      have le := card_le_card sub
      rw [Nat.card_Icc] at le
      rw [← sum_erase_add _ _ js,← card_erase_add_one js]
      have eq := card_erase_add_one js
      rw [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul,Nat.mul_add]
      omega
    · rw [not_nonempty_iff_eq_empty.mp b]
      simp

theorem dedup_sum (s : Multiset ℕ) : (∑ i ∈ s.toFinset, i) ≤ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons v s ih =>
    rw [Multiset.toFinset_cons,Multiset.sum_cons]
    by_cases h : v ∈ s.toFinset
    · rw [insert_eq_of_mem h]
      omega
    rw [sum_insert h]
    omega

theorem permutation_bound (h : 0 < n) (le : m ≤ n) (σ : Equiv.Perm (Fin m)) :
    orderOf σ ≤ n ^ Nat.sqrt (2*n) := by
  let S := σ.cycleType.toFinset
  have pos : ∀ i ∈ S, 0 < i := fun i hi =>
    lt_trans Nat.zero_lt_one (Equiv.Perm.one_lt_of_mem_cycleType (Multiset.mem_toFinset.mp hi))
  have bound : (∑ i ∈ S, i) ≤ n := by
    have t := σ.sum_cycleType_le
    rw [Fintype.card_fin] at t
    exact (dedup_sum _).trans (t.trans le)
  have size : S.card ≤ Nat.sqrt (2*n) := Nat.le_sqrt.mpr
    ((square_bound _ pos).trans (Nat.mul_le_mul_left _ bound))
  have dvd : orderOf σ ∣ ∏ i ∈ S, i := by
    rw [← Equiv.Perm.lcm_cycleType, Multiset.lcm_dvd]
    intro i hi
    exact dvd_prod_of_mem (fun j => j) (show i ∈ S from Multiset.mem_toFinset.mpr hi)
  have each : ∀ i ∈ S, i ≤ n := fun _ hi =>
    (single_le_sum (f := fun j => j) (fun _ _ => Nat.zero_le _) hi).trans bound
  exact (Nat.le_of_dvd (prod_pos pos) dvd).trans
    ((prod_le_pow_card S (fun i => i) n each).trans (Nat.pow_le_pow_right h size))

theorem landau_bound (h : 0 < n) (le : m ≤ n) : landau m ≤ n ^ Nat.sqrt (2*n) :=
  Finset.sup_le (fun σ _ => permutation_bound h le σ)

end
end Mex
