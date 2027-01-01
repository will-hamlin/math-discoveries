import Columns

/-! The second count uses rows. The two error contributions share a single allowance of n. -/

namespace Chomp.Scale
open Finset
open scoped Classical
noncomputable section

def demands (n q r : ℕ) := (range q).filter (fun j => r < j ∧ traceAt n j < f q r)
def workAt (n q r : ℕ) := (range q).filter (fun t => r < t ∧ f t r ∈ pastSet n q)
def unneeded (n q r : ℕ) := (workAt n q r).filter (fun t => f q r ≤ f t r)
def bill (n q r : ℕ) := (range q).filter (fun j => j ≤ r ∧ f q r ≤ traceAt n j)
def W (n q : ℕ) := ∑ r ∈ range n, (bill n q r).card
def Zed (n q : ℕ) := ∑ r ∈ range n, (unneeded n q r).card

variable {n q p r t j : ℕ}

theorem forced (nq : n ≤ q) (live : q < f q n) (rn : r < n) (h : j ∈ demands n q r) (ne : traceAt n j ∉ doubleUse n q) :
    ∃ t ∈ workAt n q r, ¬f q r ≤ f t r ∧ f t r = traceAt n j := by
  obtain ⟨jn,rj,up⟩ := mem_filter.mp h
  have oldj : traceAt n j ∈ pastSet n q := mem_image.mpr ⟨j,jn,rfl⟩
  have := trace_above n j
  rcases cover (show r ≤ q by omega) (show r < traceAt n j by omega) up with ⟨t,lt,e⟩ | ⟨s,sr,e⟩
  · by_cases before : t ≤ r
    · rw [Nat.min_eq_right before] at e
      have ep := (on_diag (show t ≤ n by omega)).trans (show D t = traceAt n j from e)
      have := trace_ne nq live (show t < j by omega) (mem_range.mp jn) ep
      contradiction
    rw [Nat.min_eq_left (show r ≤ t by omega)] at e
    refine ⟨t,mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,?_⟩,by omega,e⟩
    rwa [e]
  · exact False.elim (ne (mem_inter.mpr ⟨oldj,mem_image.mpr
      ⟨s,mem_range.mpr (sr.trans rn),e⟩⟩))

theorem row_budget (nq : n ≤ q) (live : q < f q n) (rn : r < n) :
    (demands n q r).card + (unneeded n q r).card ≤
    (workAt n q r).card + if q < f q r then (doubleUse n q).card else 0 := by
  let useful := (workAt n q r).filter (fun t => ¬f q r ≤ f t r)
  let err := if q < f q r then doubleUse n q else ∅
  have sub : (demands n q r).image (traceAt n) ⊆ useful.image (fun t => f t r) ∪ err := by
    intro p hp
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hp
    rw [mem_union]
    by_cases c : traceAt n j ∈ doubleUse n q
    · have a := (mem_filter.mp hj).2.2
      have := double_large nq live c
      right
      rwa [show err = doubleUse n q by simp [err,show q < f q r by omega]]
    obtain ⟨t,ht,b,e⟩ := forced nq live rn hj c
    exact .inl (mem_image.mpr ⟨t,mem_filter.mpr ⟨ht,b⟩,e⟩)
  have bi := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right card_image_le _))
  rw [card_image_of_injOn (trace_one nq live (show demands n q r ⊆ range q from filter_subset _ _))] at bi
  have a : (unneeded n q r).card + useful.card = (workAt n q r).card :=
    card_filter_add_card_filter_not _
  have h : err.card = if q < f q r then (doubleUse n q).card else 0 := by
    unfold err
    split <;> simp
  omega

theorem transpose_count (S T : Finset ℕ) (P : ℕ → ℕ → Prop)
    [∀ i j, Decidable (P i j)] :
    (∑ i ∈ S, (T.filter (P i)).card) = ∑ j ∈ T, (S.filter (fun i => P i j)).card := by
  simp only [card_eq_sum_ones, sum_filter]
  rw [sum_comm]

theorem extra_total (n q : ℕ) : (∑ j ∈ range q, (extraRows n q j).card) = W n q :=
  transpose_count _ _ (fun j r => j ≤ r ∧ f q r ≤ traceAt n j)

theorem high_total (n q : ℕ) :
    (∑ j ∈ range q, (high n q j).card) = ∑ r ∈ range n, (demands n q r).card :=
  transpose_count _ _ (fun j r => r < j ∧ traceAt n j < f q r)

theorem work_total (n q : ℕ) :
    (∑ j ∈ range q, (traffic n q j).card) = ∑ r ∈ range n, (workAt n q r).card := by
  unfold workAt
  rw [← transpose_count (range q) (range n) (fun j r => r < j ∧ f j r ∈ pastSet n q)]
  apply sum_congr rfl
  intro j hj
  have := mem_range.mp hj
  congr 1
  ext r
  simp only [traffic,mem_range,mem_filter]
  constructor
  · rintro ⟨a,b⟩
    exact ⟨by omega,by omega,b⟩
  · rintro ⟨a,b,c⟩
    exact ⟨by omega,c⟩

def outside (n q : ℕ) := ((range q).filter (fun j => q < traceAt n j)).card
def above (n q : ℕ) := ((range n).filter (fun r => q < f q r)).card

theorem col_total (nq : n ≤ q) (live : q < f q n) :
    (∑ r ∈ range n, (workAt n q r).card) + W n q ≤
    (∑ r ∈ range n, (demands n q r).card) + outside n q * (doubleUse n q).card := by
  have h := sum_le_sum (s:=range q) (fun j hj => column_budget nq live (mem_range.mp hj))
  rw [sum_add_distrib,sum_add_distrib,extra_total,high_total,work_total,
    ← sum_filter,sum_const,nsmul_eq_mul] at h
  exact h

theorem row_total (nq : n ≤ q) (live : q < f q n) :
    (∑ r ∈ range n, (demands n q r).card) + Zed n q ≤
    (∑ r ∈ range n, (workAt n q r).card) + above n q * (doubleUse n q).card := by
  have h := sum_le_sum (s:=range n) (fun r hr => row_budget nq live (mem_range.mp hr))
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul] at h
  exact h

theorem pool (nq : n ≤ q) (live : q < f q n) :
    W n q + Zed n q ≤ n * loss n q := by
  have a := row_total nq live
  have b := col_total nq live
  have c := Nat.mul_le_mul (show outside n q + above n q ≤ n from complementary nq live)
    (double_bound nq)
  rw [Nat.add_mul] at c
  omega

end
end Chomp.Scale
