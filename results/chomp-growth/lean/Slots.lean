import Weights

/-!
A slot (r,t) is available when the row r has begun but has not yet become
constant. The permanent rows take up at most half of the row indices, up
to rounding. The total weighted capacity is controlled by the diagonal.
-/

namespace Chomp.Scale
open Finset
open scoped Classical
noncomputable section

def Retires (r : ℕ) : Prop := ∃ p, Start p r

def permanent (t : ℕ) := (range t).filter (fun r => ¬Retires r)
def active (t : ℕ) := (range t).filter (fun r => t < f t r)
def slots (N r : ℕ) := (range N).filter (fun t => r ∈ active t)

theorem width_card (p : ℕ) :
    (widths p).toFinset.card = (widths p).length :=
  List.toFinset_card_of_nodup (distinct_select (distinct_interval _ _))

theorem width_mem {p y : ℕ} :
    y ∈ (widths p).toFinset ↔ (1 ≤ y ∧ y < p+1) ∧ WinsThird y := by
  simp [widths]

/-- Any infinite row before t uses the minimum future start. Each other
smaller start has already claimed a distinct finite row before t. -/
theorem permanent_bound (t : ℕ) : 2 * (permanent t).card ≤ t + 1 := by
  obtain ⟨p, m⟩ := row_min_exists t
  obtain ⟨⟨s, ts, a⟩, minimal⟩ := minimum_later m
  have ps := a.1
  have sub : permanent t ⊆ (others p).toFinset.image Prod.snd := by
    intro r hr
    obtain ⟨hr, never⟩ := mem_filter.mp hr
    have rt := mem_range.mp hr
    rcases prebook a (show r < s by omega) with l | ⟨q, rq, qp, hit⟩
    · exact False.elim (never ⟨_, frozen (show r ≤ p by omega) (Nat.le_of_lt l)⟩)
    · apply mem_image.mpr
      refine ⟨(q,r), ?_, rfl⟩
      rw [List.mem_toFinset, mem_others]
      exact ⟨qp, Nat.le_of_lt rq, board (Nat.le_of_lt rq) (Nat.le_of_lt qp) hit⟩
  have h1 := (card_le_card sub).trans card_image_le
  rw [List.toFinset_card_of_nodup (others_distinct p),
      frequency (outer_iff.mp ⟨s, a⟩)] at h1
  let finite := (range t).filter Retires
  have sub' : (widths p).toFinset ⊆ insert p (finite.image (f p)) := by
    intro x hx
    obtain ⟨⟨_, xp⟩, y⟩ := width_mem.mp hx
    obtain ⟨r, ar⟩ := outer_iff.mpr y
    by_cases eq : x = p
    · exact mem_insert.mpr (.inl eq)
    have rt : r < t := by
      by_contra bad
      have := minimal x r (by omega) ar
      omega
    exact mem_insert.mpr (.inr (mem_image.mpr
      ⟨r, mem_filter.mpr ⟨mem_range.mpr rt, x, ar⟩, freeze ar (by omega)⟩))
  have h2 := card_le_card sub'
  rw [width_card] at h2
  have h3 : (insert p (finite.image (f p))).card ≤ (finite.image (f p)).card+1 :=
    card_insert_le _ _
  have h4 : (finite.image (f p)).card ≤ finite.card := card_image_le
  have h5 : finite.card + (permanent t).card = t := by
    rw [show finite.card + (permanent t).card = (range t).card from
      card_filter_add_card_filter_not Retires, card_range]
  omega

/-- Each width reached by a start has a frozen entry at t. -/
theorem active_bound (t : ℕ) :
    (active t).card ≤ ((range t).filter (fun i => D i ≤ t)).card := by
  let frozenAt := (range t).filter (fun r => ¬ t < f t r)
  have sub : (widths t).toFinset ⊆ frozenAt.image (f t) := by
    intro x hx
    obtain ⟨⟨_, xt⟩, y⟩ := width_mem.mp hx
    obtain ⟨r, a⟩ := outer_iff.mpr y
    have e := freeze a (show x ≤ t by omega)
    have := a.1
    exact mem_image.mpr ⟨r, mem_filter.mpr ⟨mem_range.mpr (by omega), by omega⟩, e⟩
  have h := (card_le_card sub).trans card_image_le
  rw [width_card] at h
  have ht : (active t).card + frozenAt.card = t :=
    (card_filter_add_card_filter_not (s := range t) (fun r => t < f t r)).trans (card_range _)
  have he : (range t).filter (fun i => D i ≤ t) = (small t).toFinset := by
    ext
    simp [small]
  have hd : (small t).Nodup := distinct_select List.nodup_range
  rw [he, List.toFinset_card_of_nodup hd, middle_count]
  have := width_partition t
  omega

theorem slot_mem {N r t : ℕ} :
    t ∈ slots N r ↔ t < N ∧ r < t ∧ t < f t r := by
  simp [slots, active]

theorem slot_height {r p t N : ℕ} (a : Start p r) (h : t ∈ slots N r) :
    r < t ∧ t < p := by
  obtain ⟨_, l, z⟩ := slot_mem.mp h
  by_cases u : p ≤ t
  · rw [freeze a u] at z
    omega
  omega

theorem slots_count (N k : ℕ) :
    (∑ r ∈ range N, ∑ t ∈ slots N r, w k t) =
    ∑ t ∈ range N, (active t).card * w k t := by
  simp only [slots, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro t ht
  have eq : (range N).filter (fun r => r ∈ active t) = active t := by
    ext r
    rw [mem_filter, mem_range]
    have := mem_range.mp ht
    simp only [active, mem_filter, mem_range]
    omega
  rw [← sum_filter, eq, sum_const, nsmul_eq_mul]

theorem slot_budget {k : ℕ} (hk : 0 < k) (N : ℕ) :
    (∑ r ∈ range N, ∑ t ∈ slots N r, w k t) ≤ X k N := by
  rw [slots_count]
  calc
    _ ≤ ∑ t ∈ range N, ∑ i ∈ range N, if D i ≤ t then w k t else 0 := by
      apply sum_le_sum
      intro t ht
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (wpos hk t).le
      have sub : (range t).filter (fun i => D i ≤ t) ⊆
          (range N).filter (fun i => D i ≤ t) := by
        intro i hi
        obtain ⟨it, e⟩ := mem_filter.mp hi
        exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp it).trans (mem_range.mp ht)), e⟩
      exact_mod_cast (active_bound t).trans (card_le_card sub)
    _ ≤ X k N := by
      rw [sum_comm]
      apply sum_le_sum
      intro i _
      rw [← sum_filter]
      have eq : (range N).filter (fun t => D i ≤ t) = Ico (D i) N := by
        ext; simp [and_comm]
      rw [eq]
      by_cases h : D i ≤ N
      · rw [telescope h]
        exact sub_le_self _ (mpos hk _).le
      · rw [Ico_eq_empty_of_le (by omega : N ≤ D i), sum_empty]
        exact (mpos hk _).le

end
end Chomp.Scale
