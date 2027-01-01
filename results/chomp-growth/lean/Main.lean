import Hits

/-! Positive lower density for both types of crossing, including any
fixed additive margin. No ordering or convergence assumption is made. -/

namespace Chomp.Scale
open Finset
open scoped Classical
noncomputable section

variable {k K N m : ℕ}

theorem dyadic (hk : 0 < k) (m : ℕ) :
    (m:ℚ) ≤ 2 * L k (2^m*k - k) := by
  induction m with
  | zero => simp [L]
  | succ m ih =>
    let n := 2^m*k - k
    change (m:ℚ) ≤ 2 * L k n at ih
    let a := n+k
    have pos : 0 < a := by unfold a; omega
    have growth : (1:ℚ)/2 ≤ ∑ t ∈ range a, mass k (n+t) := by
      calc
        _ = ∑ _t ∈ range a, (1:ℚ)/(2*a) := by
          rw [sum_const, card_range, nsmul_eq_mul]
          have hq : (0:ℚ) < a := by exact_mod_cast pos
          field_simp
        _ ≤ _ := by
          apply sum_le_sum
          intro i hi
          have il := mem_range.mp hi
          unfold mass
          apply one_div_le_one_div_of_le (hpos hk _)
          unfold height a at *
          push_cast
          exact_mod_cast (show n+i+k ≤ 2*(n+k) by omega)
    have z : k ≤ 2^m*k := by
      have e : 1 ≤ 2^m := Nat.succ_le_of_lt (by positivity)
      simpa using Nat.mul_le_mul_right k e
    have eq : 2^(m+1)*k - k = n + a := by
      rw [pow_succ,mul_comm (2^m),mul_assoc]
      unfold a n
      omega
    rw [eq]
    unfold L at ih ⊢
    rw [sum_range_add]
    push_cast
    linarith only [ih,growth]

theorem enough (hk : 0 < k) (cut : K ≤ k) (size : 300000 ≤ m)
    (hN : 2^m*k ≤ N) : k ≤ count (High K) N ∧ k ≤ count (Many K) N := by
  have grow : L k (2^m*k-k) ≤ L k N := by
    have sub : range (2^m*k-k) ⊆ range N := range_mono (by omega)
    exact sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => (mpos hk i).le)
  have lb : (300000:ℚ) ≤ m := by exact_mod_cast size
  have big : 150000 ≤ L k N := by linarith only [dyadic hk m,grow,lb]
  have hz (P : ℕ → Prop) (h : 1 ≤ hits P k N) : k ≤ count P N := by
    have inq := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℚ) k)
    rw [mul_one] at inq
    exact_mod_cast inq.trans (count_bound hk P N)
  exact ⟨hz _ (by linarith only [big,high_hits hk cut N]),
    hz _ (by linarith only [big,many_hits hk cut N])⟩

theorem density (size : 300000 ≤ m) (cut : K * 2^m ≤ N) :
    N / 2^m ≤ count (High K) N ∧ N / 2^m ≤ count (Many K) N := by
  have p : 0 < 2^m := by positivity
  by_cases h : N / 2^m = 0
  · rw [h]
    exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  exact enough (Nat.pos_of_ne_zero h) ((Nat.le_div_iff_mul_le p).mpr cut) size (Nat.mul_div_le _ _)

theorem large {P : ℕ → Prop} (h : m < count P N) : ∃ q, m ≤ q ∧ P q := by
  by_contra d
  have sub : (range N).filter P ⊆ range m := by
    intro q hq
    exact mem_range.mpr (lt_of_not_ge (fun e => d ⟨q,e,(mem_filter.mp hq).2⟩))
  exact (not_le_of_gt h) ((card_le_card sub).trans (le_of_eq (card_range _)))

theorem frequent (K m : ℕ) :
    (∃ q, m ≤ q ∧ High K q) ∧ (∃ q, m ≤ q ∧ Many K q) := by
  suffices h : ∀ u : ℕ, 300000 ≤ u →
      (∃ q, m ≤ q ∧ High K q) ∧ (∃ q, m ≤ q ∧ Many K q) from h _ le_rfl
  intro u hu
  let k := m+K+1
  have h := enough (show 0 < k by unfold k; omega) (show K ≤ k by unfold k; omega)
    hu (le_refl _)
  exact ⟨large ((show m < k by unfold k; omega).trans_le h.1),
    large ((show m < k by unfold k; omega).trans_le h.2)⟩

theorem unbounded (K : ℕ) : ∃ q : ℕ, 1621*q+K < 1000*D q := by
  obtain ⟨q,_,h⟩ := (frequent K 0).1
  exact ⟨q,h⟩

/-- Directly in terms of the three possible bites. -/
theorem losing_boards (K m : ℕ) :
    ∃ p q : ℕ, m ≤ q ∧ q < p ∧ Losing p q q ∧ 1621*q+K < 1000*p := by
  obtain ⟨q,le,h⟩ := (frequent K m).1
  have gt := diagonal_gt q
  exact ⟨D q,q,le,gt,board (Nat.le_refl q) gt.le rfl,h⟩

/-- In infinitely many prefixes, more than 38.2 percent of widths
admit a winning third-row bite, even after a fixed additive margin. -/
theorem winning_bites (K m : ℕ) :
    ∃ q : ℕ, m ≤ q ∧ 191*q+K < 500 * (select (interval 1 (q+1))
      (fun x => ∃ r < x, Losing x x r)).length := (frequent K m).2

end
end Chomp.Scale
