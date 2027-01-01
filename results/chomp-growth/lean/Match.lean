import Slots
import Mathlib.Algebra.BigOperators.Field

/-! A repeated diagonal label matches two distinct dates on one row.
Both copies of a date have capacity one on that row. -/

namespace Chomp.Scale
open Finset
open scoped Classical
noncomputable section

abbrev Edge := ℕ × ℕ
def seen (q t : ℕ) : Prop := ∃ r < t, f q r = D t
def incoming (q : ℕ) := (range q).filter (seen q)
def host (e : Edge) : ℕ :=
  if h : seen e.2 e.1 then Classical.choose h else 0
def edges (N : ℕ) :=
  (range N ×ˢ range N).filter (fun e => e.1 ∈ incoming e.2)
def row (N r : ℕ) := (edges N).filter (fun e => host e = r)
def short (N : ℕ) := (edges N).filter (fun e => Retires (host e))
def long (N : ℕ) := (edges N).filter (fun e => ¬ Retires (host e))

def sources (k : ℕ) (S : Finset Edge) := ∑ e ∈ S, w k e.1
def targets (k : ℕ) (S : Finset Edge) := ∑ e ∈ S, w k e.2
def cap (k N r : ℕ) := ∑ t ∈ slots N r, w k t

variable {N r k q t : ℕ} {e e' : Edge}

theorem mem_incoming : t ∈ incoming q ↔ t < q ∧ seen q t := by
  simp [incoming]

theorem edge_iff : e ∈ edges N ↔ e.2 < N ∧ e.1 < e.2 ∧ seen e.2 e.1 := by
  simp only [edges, mem_filter, mem_product, mem_range, mem_incoming]
  constructor
  · rintro ⟨⟨_, a⟩, b, c⟩
    exact ⟨a,b,c⟩
  · rintro ⟨a,b,c⟩
    exact ⟨⟨by omega,a⟩, b,c⟩

theorem info (h : e ∈ edges N) :
    e.2 < N ∧ e.1 < e.2 ∧ host e < e.1 ∧ f e.2 (host e) = D e.1 := by
  obtain ⟨a,b,c⟩ := edge_iff.mp h
  refine ⟨a,b,?_⟩
  rw [host, dif_pos c]
  exact Classical.choose_spec c

theorem later (h : e ∈ edges N) : e.2 < D e.1 := by
  obtain ⟨_,l,r,a⟩ := info h
  by_contra b
  have z := frozen (show host e ≤ e.2 by omega) (show f e.2 (host e) ≤ e.2 by omega)
  exact exclusive (show Outer (f e.2 (host e)) from ⟨host e,z⟩) ⟨e.1,a.symm⟩

theorem both (h : e ∈ edges N) :
    e.1 ∈ slots N (host e) ∧ e.2 ∈ slots N (host e) := by
  obtain ⟨u,l,r,a⟩ := info h
  have d := later h
  rw [slot_mem, slot_mem]
  refine ⟨⟨by omega,r,?_⟩,by omega,by omega,by omega⟩
  by_contra g
  have eq := freeze (frozen (Nat.le_of_lt r) (Nat.le_of_not_lt g))
    (show f e.1 (host e) ≤ e.2 by omega)
  omega

theorem at_host (h : e ∈ edges N) (h' : e' ∈ edges N) (same : host e = host e')
    (eq : e.1 = e'.1 ∨ e.2 = e'.2) : e = e' := by
  obtain ⟨_,l,r,a⟩ := info h
  obtain ⟨_,l',r',a'⟩ := info h'
  have v := later h
  have v' := later h'
  rw [← same] at a' r'
  rcases eq with et | eq
  · rw [← et] at a' v'
    by_cases x : e.2 < e'.2
    · exact False.elim (row_distinct (show host e ≤ e.2 by omega) x
        (Nat.le_of_lt v') a' a)
    by_cases y : e'.2 < e.2
    · exact False.elim (row_distinct (show host e ≤ e'.2 by omega) y
        (Nat.le_of_lt v) a a')
    exact Prod.ext et (by omega)
  · rw [← eq] at a'
    exact Prod.ext (diagonal_injective (a.symm.trans a')) eq

theorem row_sub (h : e ∈ row N r) :
    e.1 ∈ slots N r ∧ e.2 ∈ slots N r := by
  obtain ⟨he,eq⟩ := mem_filter.mp h
  subst r
  exact both he

theorem row_sums (k N r : ℕ) :
    sources k (row N r) = ∑ i ∈ (row N r).image Prod.fst, w k i ∧
    targets k (row N r) = ∑ i ∈ (row N r).image Prod.snd, w k i ∧
    ((row N r).image Prod.fst).card = ((row N r).image Prod.snd).card := by
  have a : Set.InjOn (@Prod.fst ℕ ℕ) ↑(row N r) := by
    intro x hx y hy he
    obtain ⟨u,v⟩ := mem_filter.mp hx
    obtain ⟨u',v'⟩ := mem_filter.mp hy
    exact at_host u u' (v.trans v'.symm) (.inl he)
  have b : Set.InjOn (@Prod.snd ℕ ℕ) ↑(row N r) := by
    intro x hx y hy he
    obtain ⟨u,v⟩ := mem_filter.mp hx
    obtain ⟨u',v'⟩ := mem_filter.mp hy
    exact at_host u u' (v.trans v'.symm) (.inr he)
  rw [sum_image a, sum_image b, card_image_of_injOn a, card_image_of_injOn b]
  exact ⟨rfl,rfl,rfl⟩

theorem src_sub (N r : ℕ) : (row N r).image Prod.fst ⊆ slots N r := by
  intro x h
  obtain ⟨e, he, rfl⟩ := mem_image.mp h
  exact (row_sub he).1

theorem dst_sub (N r : ℕ) : (row N r).image Prod.snd ⊆ slots N r := by
  intro x h
  obtain ⟨e, he, rfl⟩ := mem_image.mp h
  exact (row_sub he).2

theorem row_spent (hk : 0 < k) (N r : ℕ) :
    sources k (row N r) ≤ cap k N r := by
  rw [(row_sums k N r).1]
  exact sum_le_sum_of_subset_of_nonneg (src_sub _ _) (fun i _ _ => (wpos hk i).le)

theorem rows_total (k N : ℕ) :
    ∑ r ∈ range N, sources k (row N r) = sources k (edges N) := by
  apply sum_fiberwise_of_maps_to (g := host)
  intro e he
  obtain ⟨a,b,c,_⟩ := info he
  exact mem_range.mpr (by omega)

theorem diff_short (k N : ℕ) :
    (∑ r ∈ range N, if Retires r then
      sources k (row N r) - targets k (row N r) else 0) =
    sources k (short N) - targets k (short N) := by
  have m : ∀ e ∈ short N, host e ∈ range N := by
    intro e he
    obtain ⟨a,b,c,_⟩ := info (mem_filter.mp he).1
    exact mem_range.mpr (by omega)
  unfold sources targets
  rw [← sum_fiberwise_of_maps_to m (fun e => w k e.1),
      ← sum_fiberwise_of_maps_to m (fun e => w k e.2), ← sum_sub_distrib]
  apply sum_congr rfl
  intro r _
  by_cases h : Retires r
  · have a : (short N).filter (fun e => host e = r) = row N r := by
      ext e
      simp only [short,row,mem_filter]
      exact ⟨fun v => ⟨v.1.1,v.2⟩, fun v => ⟨⟨v.1,v.2.symm ▸ h⟩,v.2⟩⟩
    rw [if_pos h,a]
  · have a : (short N).filter (fun e => host e = r) = ∅ := by
      ext e
      simp only [short, mem_filter, notMem_empty, iff_false]
      exact fun v => h (v.2 ▸ v.1.2)
    rw [if_neg h,a,sum_empty,sum_empty,sub_zero]

theorem short_total (k N : ℕ) :
    sources k (short N) + sources k (long N) = sources k (edges N) :=
  sum_filter_add_sum_filter_not (edges N) (fun e => Retires (host e)) (fun e => w k e.1)

theorem long_bound (hk : 0 < k) (N : ℕ) :
    sources k (long N) ≤ L k N / 2 := by
  have h : ∀ e ∈ long N, e.1 ∈ range N := by
    intro e he
    obtain ⟨u,l,_⟩ := info (mem_filter.mp he).1
    exact mem_range.mpr (by omega)
  unfold sources L
  rw [← sum_fiberwise_of_maps_to h (fun e => w k e.1), sum_div]
  apply sum_le_sum
  intro t ht
  let group := (long N).filter (fun e => e.1 = t)
  have le : group.card ≤ (permanent t).card := by
    apply card_le_card_of_injOn host
    · intro e he
      obtain ⟨a,a'⟩ := mem_filter.mp he
      obtain ⟨b,never⟩ := mem_filter.mp a
      have v := (info b).2.2.1
      exact mem_filter.mpr ⟨mem_range.mpr (by omega), never⟩
    · intro e he u hu same
      obtain ⟨a,v⟩ := mem_filter.mp he
      obtain ⟨b,y⟩ := mem_filter.mp hu
      exact at_host (mem_filter.mp a).1 (mem_filter.mp b).1 same (.inl (v.trans y.symm))
  have x : ∑ e ∈ group, w k e.1 = (group.card:ℚ) * w k t := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl (fun _ he => congrArg (w k) (mem_filter.mp he).2)
  have low := permanent_bound t
  have gt : 2 * (group.card:ℚ) ≤ height k t := by
    unfold height
    exact_mod_cast (show 2*group.card ≤ t+k by omega)
  rw [x]
  have j := mul_le_mul_of_nonneg_right gt (wpos hk t).le
  linarith [weighted_age hk t]

end
end Chomp.Scale
