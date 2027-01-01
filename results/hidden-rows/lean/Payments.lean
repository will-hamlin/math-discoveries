import Waiting

/-! A start whose index is large relative to its width contributes to W. A squared excess transfers this to all widths. -/

namespace Chomp.Scale
open Finset
open scoped Classical
noncomputable section

variable {n q m p r t : ℕ}

def cost (p : ℕ) := sourceOf p + 1 - M p
def excess (t : ℕ) := 5*A t - 2*t
def paid (t : ℕ) := if Outer t then excess t else 0
def spent (m : ℕ) := ∑ p ∈ (widths m).toFinset, cost p

theorem cost_bill (nq : n ≤ q) (a : Start p r) (le : p ≤ n) : cost p ≤ (bill n q r).card := by
  have sub : range (r+1) ⊆ diagSet p ∪ bill n q r := by
    intro j h
    have jr := mem_range.mp h
    have := a.1
    rw [mem_union,mem_diagSet]
    by_cases small : D j ≤ p
    · exact .inl small
    exact .inr (mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,by
      rw [freeze a (le.trans nq),on_diag (show j ≤ n by omega)]
      omega⟩)
  have bd := (card_le_card sub).trans (card_union_le _ _)
  rw [card_range] at bd
  rw [cost,of_start a,M]
  omega

theorem cost_large (a : Start p r) :
    10*A p + 2 ≤ 4*p + 5*cost p ∧ 6*A p ≤ 4*r + cost p + 2 := by
  have c := complement p
  have lo := source_lower a
  rw [cost,of_start a]
  omega

theorem sum_bill (nq : n ≤ q) (le : m ≤ n) :
    spent m ≤ ∑ r ∈ fixedRows m, (bill n q r).card := by
  have inj : Set.InjOn sourceOf ↑(widths m).toFinset := by
    intro p hp y hy e
    have a := of_outer (outer_iff.mpr (width_mem.mp hp).2)
    have b := of_outer (outer_iff.mpr (width_mem.mp hy).2)
    rw [e] at a
    exact start_injective a b
  rw [fixedRows,sum_image inj]
  apply sum_le_sum
  intro p hp
  obtain ⟨⟨_,pm⟩,o⟩ := width_mem.mp hp
  exact cost_bill nq (of_outer (outer_iff.mpr o)) (by omega)

theorem spent_le (nq : n ≤ q) (le : m ≤ n) : spent m ≤ W n q := by
  refine (sum_bill nq le).trans (sum_le_sum_of_subset ?_)
  intro r h
  obtain ⟨p,pm,a⟩ := fixed_mem.mp h
  have := a.1
  exact mem_range.mpr (by omega)

theorem excess_step (t : ℕ) :
    excess (t+1)^2 + 4*excess (t+1) ≤ excess t^2 + 10*paid (t+1) := by
  by_cases z : excess (t+1) = 0
  · rw [z]
    simp
  have h : excess (t+1) + 2 ≤ excess t + (if Outer (t+1) then 5 else 0) := by
    unfold excess at *
    rw [A_step] at z ⊢
    split at z <;> split <;> omega
  have quad : 2*excess (t+1)*excess t ≤ excess (t+1)^2 + excess t^2 := by
    have e : 2*(excess (t+1):ℤ)*excess t ≤ (excess (t+1):ℤ)^2 + (excess t:ℤ)^2 := by
      nlinarith [sq_nonneg ((excess (t+1):ℤ) - excess t)]
    exact_mod_cast e
  have d := Nat.mul_le_mul_left (excess (t+1)) h
  unfold paid
  by_cases a : Outer (t+1)
  · rw [if_pos a] at d ⊢
    nlinarith
  · rw [if_neg a] at d ⊢
    nlinarith

theorem excess_total (m : ℕ) :
    excess m^2 + 4*(∑ t ∈ range (m+1), excess t) ≤ 10*(∑ t ∈ range (m+1), paid t) := by
  induction m with
  | zero =>
    have h : excess 0 = 0 := by unfold excess; have := A_le 0; omega
    simp [h]
  | succ m ih =>
    rw [sum_range_succ _ (m+1),sum_range_succ _ (m+1)]
    have := excess_step m
    omega

theorem excess_budget (m : ℕ) :
    4*(∑ t ∈ range m, excess t) ≤ 25*spent m := by
  have eq : (range (m+1)).filter Outer = (widths m).toFinset := by
    ext p
    rw [mem_filter,mem_range,width_mem,← outer_iff]
    constructor
    · rintro ⟨l,r,a⟩
      have := a.1
      exact ⟨⟨by omega,l⟩,r,a⟩
    exact fun h => ⟨h.1.2,h.2⟩
  have pay : 2*(∑ t ∈ range (m+1), paid t) ≤ 5*spent m := by
    unfold paid spent
    rw [← sum_filter,eq,mul_sum,mul_sum]
    apply sum_le_sum
    intro p hp
    have h := (cost_large (of_outer (outer_iff.mpr (width_mem.mp hp).2))).1
    unfold excess
    omega
  have h := excess_total m
  rw [sum_range_succ excess] at h
  omega

end
end Chomp.Scale
