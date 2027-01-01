import Payments

/-! Convert a count along permanent rows into a square. The estimate keeps the cost at small start widths separate. -/

namespace Chomp.Scale
open Finset
open scoped Classical
noncomputable section

variable {q t m n : ℕ}

theorem sum_indices (m : ℕ) :
    I m ^ 2 = 2 * (∑ t ∈ permanent m, I t) + I m := by
  induction m with
  | zero => simp [I,permanent]
  | succ m ih =>
    by_cases h : Retires m
    · have a : permanent (m+1) = permanent m := by
        simp [permanent,range_add_one,filter_insert,h]
      have e : I (m+1) = I m := by rw [I,a,I]
      rwa [e,a]
    · have a : permanent (m+1) = insert m (permanent m) := by
        simp [permanent,range_add_one,filter_insert,h]
      have no : m ∉ permanent m := by simp [permanent]
      have e : I (m+1) = I m + 1 := by rw [I,a,card_insert_of_notMem no]; rfl
      rw [e,a,sum_insert no]
      nlinarith

theorem index_bound (t : ℕ) :
    I t ≤ 5*(waiting t).card + excess t + 3 := by
  have h : 2*I t ≤ t+1 := permanent_bound t
  have := waiting_count t
  unfold excess
  omega

theorem square_early (m : ℕ) :
    2*I m ^ 2 ≤ 20*Pairs m + 25*spent m + 14*I m := by
  have a := sum_le_sum (s:=permanent m) (fun t _ => index_bound t)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at a
  have sub : permanent m ⊆ range m := filter_subset _ _
  have b : (∑ t ∈ permanent m, excess t) ≤ ∑ t ∈ range m, excess t :=
    sum_le_sum_of_subset sub
  have c := sum_indices m
  have d := excess_budget m
  have e : (permanent m).card = I m := rfl
  simp only [Nat.cast_id,e] at a
  unfold Pairs
  omega

end
end Chomp.Scale
