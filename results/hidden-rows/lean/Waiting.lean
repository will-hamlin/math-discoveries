import Pool
import Sources

/-! Each active interval of a row that eventually freezes has to pay for its permanent indices. -/

namespace Chomp.Scale
open Finset
open scoped Classical
noncomputable section

variable {n q m p r t j s : ℕ}

def Early (n r t : ℕ) : Prop :=
  r < t ∧ Outer (f t r) ∧ t ≤ sourceOf (f t r) ∧ f t r ≤ n

def visits (n r : ℕ) := (range n).filter (Early n r)
def during (m r : ℕ) := (slots m r).filter (fun t => ¬Retires t)
def laterSlots (m r : ℕ) := (slots m r).filter (fun t => Retires t)
def waiting (t : ℕ) := (active t).filter Retires
def Pairs (m : ℕ) := ∑ t ∈ permanent m, (waiting t).card

theorem diagonal_after (a : Start p r) (h : r ≤ j) : p < D j := by
  by_cases u : p ≤ j
  · exact lt_of_le_of_lt u (diagonal_gt j)
  obtain ⟨b,l,e⟩ := propagation a h (by omega)
  have := diagonal_strict (show b < j by omega)
  omega

theorem alive (a : Start p r) (h : r < t) (l : t < p) : t < f t r := by
  by_contra bad
  have := start_injective a (frozen h.le (by omega))
  omega

theorem visit_budget (nq : n ≤ q) : (∑ r ∈ range n, (visits n r).card) ≤ W n q := by
  unfold visits
  rw [transpose_count (range n) (range n) (Early n), ← extra_total]
  refine le_trans ?_ (sum_le_sum_of_subset (range_mono nq))
  apply sum_le_sum
  intro t ht
  have tn := mem_range.mp ht
  let S := (range n).filter (fun r => Early n r t)
  let g (r : ℕ) := sourceOf (f t r)
  have sub : S.image g ⊆ extraRows n q t := by
    intro s hs
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hs
    obtain ⟨rt,o,l,u⟩ := (mem_filter.mp hr).2
    have a := of_outer o
    have e := a.1
    have b := freeze a (u.trans nq)
    have c := diagonal_strict rt
    have d := on_diag tn.le
    unfold g
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),l,by omega⟩
  have inj : Set.InjOn g ↑S := by
    intro r hr s hs eq
    obtain ⟨rt,o,_⟩ := (mem_filter.mp hr).2
    obtain ⟨st,o',_⟩ := (mem_filter.mp hs).2
    have a := of_outer o
    unfold g at eq
    rw [eq] at a
    exact column_injective rt.le st.le (start_injective a (of_outer o'))
  have z := card_le_card sub
  rwa [card_image_of_injOn inj] at z

theorem slot_cases (nq : n ≤ q) (hm : 2*m ≤ n+1) (a : Start p r) (h : t ∈ slots m r) :
    t ∈ unneeded n q r ∨ t ∈ visits n r ∨
    (Outer (f t r) ∧ sourceOf (f t r) ∈ laterSlots m r) := by
  obtain ⟨tm,rt,gt⟩ := slot_mem.mp h
  have ⟨_,tp⟩ := slot_height a h
  have lit := diagonal_strict rt
  have ceil := row_ceiling t
  have yn : f t r ≤ n := by omega
  rcases openings (show 0 < f t r by omega) with o | ⟨j,eq⟩
  · right
    have b := of_outer o
    by_cases early : t ≤ sourceOf (f t r)
    · exact .inl (mem_filter.mpr ⟨mem_range.mpr (by omega),rt,o,early,yn⟩)
    have l := host_lt b rt.le gt rfl
    exact .inr ⟨o,mem_filter.mpr ⟨slot_mem.mpr ⟨by omega,l,alive a l (by omega)⟩,
      ⟨_,b⟩⟩⟩
  · left
    have ij : r < j := by
      by_contra bad
      exact no_earlier_diagonal rt.le rfl (by omega : j ≤ r) (by omega) eq
    have dj := diagonal_gt j
    have pn := future_freeze a
    have := row_ceiling r
    have e := freeze a (show p ≤ q by omega)
    have d := diagonal_after a ij.le
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),rt,
      mem_image.mpr ⟨j,mem_range.mpr (by omega),(on_diag (show j ≤ n by omega)).trans eq⟩⟩,by omega⟩

theorem time_unique {u : ℕ} (h : t ∈ slots m r) (h' : u ∈ slots m r)
    (e : f t r = f u r) : t = u := by
  obtain ⟨_,a,b⟩ := slot_mem.mp h
  obtain ⟨_,a',b'⟩ := slot_mem.mp h'
  rcases lt_trichotomy t u with l | l | l
  · exact False.elim (row_distinct a.le l b'.le rfl e)
  · exact l
  exact False.elim (row_distinct a'.le l b.le rfl e.symm)

theorem interval_budget (nq : n ≤ q) (hm : 2*m ≤ n+1) (a : Retires r) :
    (during m r).card ≤ (unneeded n q r).card + (visits n r).card := by
  obtain ⟨p,b⟩ := a
  let other := (slots m r).filter (fun t => Outer (f t r) ∧ sourceOf (f t r) ∈ laterSlots m r)
  let g (t : ℕ) := sourceOf (f t r)
  have sub : other.image g ⊆ laterSlots m r := by
    intro s hs
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hs
    exact (mem_filter.mp ht).2.2
  have inj : Set.InjOn g ↑other := by
    intro t ht u hu e
    obtain ⟨h,o,_⟩ := mem_filter.mp ht
    obtain ⟨h',o',_⟩ := mem_filter.mp hu
    have a := of_outer o
    unfold g at e
    rw [e] at a
    exact time_unique h h' (start_injective a (of_outer o'))
  have bound := card_le_card sub
  rw [card_image_of_injOn inj] at bound
  have split : (slots m r) ⊆ (unneeded n q r ∪ visits n r) ∪ other := by
    intro t h
    rw [mem_union,mem_union]
    rcases slot_cases nq hm b h with z | v | o
    · exact .inl (.inl z)
    · exact .inl (.inr v)
    · exact .inr (mem_filter.mpr ⟨h,o⟩)
  have tot : (laterSlots m r).card + (during m r).card = (slots m r).card :=
    card_filter_add_card_filter_not _
  have all := (card_le_card split).trans (card_union_le _ _)
  have := card_union_le (unneeded n q r) (visits n r)
  omega

theorem within (h : r < t) (hp : ¬Retires r) : r ∈ active t := by
  refine mem_filter.mpr ⟨mem_range.mpr h,?_⟩
  by_contra bad
  exact hp ⟨_,frozen h.le (by omega)⟩

theorem waiting_count (t : ℕ) : (waiting t).card + I t + A t = t := by
  have eq : (active t).filter (fun r => ¬Retires r) = permanent t := by
    ext r
    rw [mem_filter,permanent,mem_filter]
    exact ⟨fun ⟨a,b⟩ => ⟨(mem_filter.mp a).1,b⟩,
      fun ⟨a,b⟩ => ⟨within (mem_range.mp a) b,b⟩⟩
  have part : (waiting t).card + I t = (active t).card := by
    unfold I
    rw [← eq]
    exact card_filter_add_card_filter_not _
  have l := active_lower t
  have u : (active t).card ≤ M t := active_bound t
  have := complement t
  omega

theorem pairs_rows (le : m ≤ n) :
    Pairs m = ∑ r ∈ range n, if Retires r then (during m r).card else 0 := by
  let V (t r : ℕ) := Retires r ∧ r ∈ active t
  have eq : Pairs m = ∑ t ∈ permanent m, ((range n).filter (V t)).card := by
    apply sum_congr rfl
    intro t ht
    have tm := mem_range.mp (mem_filter.mp ht).1
    congr 1
    ext r
    simp only [waiting,V,mem_filter,mem_range]
    constructor
    · rintro ⟨a,b⟩
      have := mem_range.mp (mem_filter.mp a).1
      exact ⟨by omega,b,a⟩
    · exact fun h => ⟨h.2.2,h.2.1⟩
  rw [eq,transpose_count]
  apply sum_congr rfl
  intro r _
  by_cases h : Retires r
  · rw [if_pos h]
    congr 1
    ext t
    simp only [permanent,V,during,slots,mem_filter,h,true_and]
    tauto
  · simp [V,h]

theorem pairs_budget (nq : n ≤ q) (hm : 2*m ≤ n+1) : Pairs m ≤ W n q + Zed n q := by
  rw [pairs_rows (show m ≤ n by omega),add_comm]
  calc
    _ ≤ ∑ r ∈ range n, ((unneeded n q r).card + (visits n r).card) := by
      apply sum_le_sum
      intro r _
      split
      next a => exact interval_budget nq hm a
      next => exact Nat.zero_le _
    _ ≤ _ := by
      rw [sum_add_distrib]
      exact Nat.add_le_add_left (visit_budget nq) _

end
end Chomp.Scale
