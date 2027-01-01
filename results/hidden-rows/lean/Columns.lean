import Path

/-! The first count, by columns, of a triangular table extended across a rectangle. -/

namespace Chomp.Scale
open Finset
open scoped Classical
noncomputable section

def low (n q j : ℕ) := (range n).filter (fun r => f q r ≤ traceAt n j)
def extraRows (n q j : ℕ) := (range n).filter (fun r => j ≤ r ∧ f q r ≤ traceAt n j)
def high (n q j : ℕ) := (range n).filter (fun r => r < j ∧ traceAt n j < f q r)
def traffic (n q j : ℕ) := (range (min n j)).filter (fun r => f j r ∈ pastSet n q)

variable {j n p q r : ℕ}

theorem split_low (n q j : ℕ) :
    min n j + (extraRows n q j).card = (low n q j).card + (high n q j).card := by
  let s := (range (min n j)).filter (fun r => f q r ≤ traceAt n j)
  have h : s.card + (high n q j).card = min n j := by
    have e : high n q j = (range (min n j)).filter (fun r => ¬f q r ≤ traceAt n j) := by
      ext r
      simp only [high,mem_filter,mem_range]
      omega
    rw [e,show s.card + _ = (range (min n j)).card from
      card_filter_add_card_filter_not (s:=range (min n j)) (fun r => f q r ≤ traceAt n j),card_range]
  have eq : low n q j = s ∪ extraRows n q j := by
    ext r
    simp only [low,s,extraRows,mem_union,mem_filter,mem_range]
    omega
  have dis : Disjoint s (extraRows n q j) := by
    apply disjoint_left.mpr
    intro r a b
    have := mem_range.mp (mem_filter.mp a).1
    have := (mem_filter.mp b).2.1
    omega
  rw [eq,card_union_of_disjoint dis]
  omega

theorem column_budget (nq : n ≤ q) (live : q < f q n) (hj : j < q) :
    (traffic n q j).card + (extraRows n q j).card ≤
      (high n q j).card + if q < traceAt n j then (doubleUse n q).card else 0 := by
  let free := (range (min n j)).filter (fun r => f j r ∉ pastSet n q)
  let err := if q < traceAt n j then doubleUse n q else ∅
  have sub : (low n q j).image (f q) ⊆ free.image (f j) ∪ err := by
    intro p hp
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hp
    obtain ⟨hr,u⟩ := mem_filter.mp hr
    have rn := mem_range.mp hr
    rw [mem_union]
    by_cases b : f q r ∈ pastSet n q
    · have a : f q r ∈ doubleUse n q := mem_inter.mpr ⟨b,mem_image.mpr ⟨r,hr,rfl⟩⟩
      have l := double_large nq live a
      right
      rwa [show err = doubleUse n q by simp [err,show q < traceAt n j by omega]]
    have ne : f q r ≠ traceAt n j := fun e => b (mem_image.mpr ⟨j,mem_range.mpr hj,e.symm⟩)
    have pos := lower (show r ≤ q by omega)
    rcases mem_union.mp (trace_fill (by omega : 0 < f q r) (show f q r < traceAt n j by omega)) with z | z
    · obtain ⟨i,hi,e⟩ := mem_image.mp z
      exact False.elim (b (mem_image.mpr ⟨i,mem_range.mpr ((mem_range.mp hi).trans hj),e⟩))
    · obtain ⟨i,hi,e⟩ := mem_image.mp z
      exact .inl (mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,by rwa [e]⟩,e⟩)
  have bi := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right card_image_le _))
  have lim : low n q j ⊆ range q := (filter_subset _ _).trans (range_mono nq)
  rw [card_image_of_injOn (column_one lim)] at bi
  have a : (traffic n q j).card + free.card = min n j :=
    (card_filter_add_card_filter_not (s:=range (min n j)) (fun r => f j r ∈ pastSet n q)).trans (card_range _)
  have b := split_low n q j
  have h : err.card = if q < traceAt n j then (doubleUse n q).card else 0 := by
    unfold err
    split <;> simp
  omega

end
end Chomp.Scale
