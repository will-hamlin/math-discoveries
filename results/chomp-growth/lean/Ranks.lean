import Sandwich

/-! Lower bound on the number of incoming edges. The diagonal values
need not increase. We only count the earlier ones below the current cap. -/

namespace Chomp.Scale
open Finset
open scoped Classical
noncomputable section

variable {k q t : ℕ}

def earlier (q : ℕ) := (range q).filter (fun t => D t ≤ D q)

theorem incoming_count (q : ℕ) :
    q + 1 + (earlier q).card ≤ D q + (incoming q).card := by
  let s := (range (q+1)).image (f q)
  let v := (earlier q).image D
  have sc : s.card = q+1 := by
    unfold s
    rw [card_image_of_injOn, card_range]
    intro r hr u hu eq
    have := mem_range.mp hr
    have := mem_range.mp hu
    exact column_injective (by omega) (by omega) eq
  have vc : v.card = (earlier q).card :=
    card_image_of_injOn (fun _ _ _ _ eq => diagonal_injective eq)
  have uni : s ∪ v ⊆ Ico 1 (D q + 1) := by
    intro x hx
    rw [mem_Ico]
    rcases mem_union.mp hx with a | b
    · obtain ⟨r,hr,rfl⟩ := mem_image.mp a
      have := mem_range.mp hr
      have h : r ≤ q := by omega
      have := lower h
      have := diagonal_max h
      omega
    · obtain ⟨t,ht,rfl⟩ := mem_image.mp b
      have := (mem_filter.mp ht).2
      have := diagonal_gt t
      omega
  have inter : s ∩ v ⊆ (incoming q).image D := by
    intro x hx
    obtain ⟨a,b⟩ := mem_inter.mp hx
    obtain ⟨t,ht,rfl⟩ := mem_image.mp b
    obtain ⟨r,hr,eq⟩ := mem_image.mp a
    have tq := mem_range.mp (mem_filter.mp ht).1
    have := mem_range.mp hr
    have rt : r < t := by
      by_contra h
      exact no_earlier_diagonal (by omega) eq (show t ≤ r by omega) tq rfl
    exact mem_image.mpr ⟨t, mem_incoming.mpr ⟨tq,r,rt,eq⟩, rfl⟩
  have a := card_le_card uni
  rw [Nat.card_Ico] at a
  have b := (card_le_card inter).trans card_image_le
  have c := card_union_add_card_inter s v
  omega

theorem ile (q : ℕ) : (incoming q).card ≤ q :=
  (card_filter_le _ _).trans (le_of_eq (card_range _))

/-- A reversal charged to t. The later diagonal takes a value strictly
between the reference line at t and the actual diagonal at t. -/
def reversedAt (c : ℚ) (k q : ℕ) := (range q).filter
  (fun t => c * height k t < height k (D q) ∧ D q < D t)

variable {c b : ℚ}

def Slope (c b : ℚ) : Prop :=
  1 ≤ c ∧ c ≤ C ∧ 0 < b ∧ 1 ≤ 7*b*b ∧ (1-b)*c = 1

theorem diagonal_rank (sl : Slope c b) (q k : ℕ) :
    height k (D q) ≤ c * height k ((earlier q).card + (reversedAt c k q).card)
      + delta c k q := by
  let j := (earlier q).card + (reversedAt c k q).card
  have cp : 0 ≤ c := by linarith [sl.1]
  by_cases qj : q ≤ j
  · have h := mul_le_mul_of_nonneg_left (hmono (k := k) qj) cp
    change height k (D q) ≤ c * height k j + delta c k q
    linarith only [h,dupper c k q]
  by_contra bad
  change ¬ height k (D q) ≤ c * height k j + delta c k q at bad
  have sub : range (j+1) ⊆ earlier q ∪ reversedAt c k q := by
    intro t ht
    have htj : t ≤ j := by have := mem_range.mp ht; omega
    have tq : t ∈ range q := mem_range.mpr (by omega)
    by_cases l : D t ≤ D q
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨tq,l⟩))
    have hi := mul_le_mul_of_nonneg_left (hmono (k:=k) htj) cp
    exact mem_union.mpr (.inr (mem_filter.mpr ⟨tq,by linarith only [hi,bad,dnn c k q],
      lt_of_not_ge l⟩))
  have h : j+1 ≤ j := by
    simpa only [card_range] using (card_le_card sub).trans (card_union_le _ _)
  omega

theorem deficit (sl : Slope c b) (k q : ℕ) :
    height k (q-(incoming q).card) ≤
      b * height k (D q) + (k + ((reversedAt c k q).card:ℚ) + delta c k q) := by
  have a := diagonal_rank sl q k
  have h : ((q - (incoming q).card : ℕ):ℚ) + (earlier q).card ≤ D q := by
    have := incoming_count q
    have := ile q
    exact_mod_cast (show q - (incoming q).card + (earlier q).card ≤ D q by omega)
  have cp : 0 < c := by linarith [sl.1]
  have e := sl.2.2.2.2
  apply le_of_mul_le_mul_left _ cp
  have u := congrArg (fun x : ℚ => x*height k (D q)) e
  have v := mul_le_mul_of_nonneg_right sl.1 (dnn c k q)
  unfold height at a u ⊢
  push_cast at a
  linarith only [a,u,v,mul_le_mul_of_nonneg_left h cp.le]

theorem reversed_total (hk : 0 < k) (c : ℚ) (N : ℕ) :
    ∑ q ∈ range N, (reversedAt c k q).card * w k q ≤ E c k N := by
  let rev (q t : ℕ) := t ∈ reversedAt c k q
  calc
    _ = ∑ q ∈ range N, ∑ t ∈ range N, if rev q t then w k q else 0 := by
      apply sum_congr rfl
      intro q hq
      have eq : (range N).filter (rev q) = reversedAt c k q := by
        ext t
        rw [mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨mem_range.mpr
          (lt_trans (mem_range.mp (mem_filter.mp h).1) (mem_range.mp hq)),h⟩⟩
      rw [← sum_filter,eq,sum_const,nsmul_eq_mul]
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro t _
      rw [← sum_filter]
      let s := (range N).filter (fun q => rev q t)
      have prop : ∀ q ∈ s, t < q ∧ c*height k t < height k (D q) ∧ D q < D t := by
        intro q hq
        exact (mem_filter.mp (mem_filter.mp hq).2).imp_left mem_range.mp
      have bound : (s.card:ℚ) ≤ delta c k t := by
        by_cases ne : s.Nonempty
        · obtain ⟨u,hu,lo⟩ := exists_min_image s D ne
          have sub : s.image D ⊆ Ico (D u) (D t) := by
            intro p hp
            obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
            exact mem_Ico.mpr ⟨lo _ hq,(prop q hq).2.2⟩
          have le := card_le_card sub
          rw [card_image_of_injOn (fun _ _ _ _ e => diagonal_injective e),Nat.card_Ico] at le
          obtain ⟨_,l,u'⟩ := prop _ hu
          have ct : (s.card:ℚ) + D u ≤ D t := by
            exact_mod_cast (show s.card + D u ≤ D t by omega)
          have du := dupper c k t
          unfold height at du l
          linarith only [ct,du,l]
        · rw [not_nonempty_iff_eq_empty.mp ne,card_empty,Nat.cast_zero]
          exact dnn _ _ _
      calc
        _ ≤ ∑ _q ∈ s, w k t := sum_le_sum (fun q hq => wanti hk (prop _ hq).1.le)
        _ ≤ _ := by
          rw [sum_const,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right bound (wpos hk _).le

end
end Chomp.Scale
