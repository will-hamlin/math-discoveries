import Match

/-! The number of widths whose unique winning opening is in row three
controls both the size of a column and the harmonic mass of the diagonal. -/

namespace Chomp.Scale
open Finset
open scoped Classical
noncomputable section

def A (q : ℕ) := (widths q).length

variable {k q : ℕ}

theorem A_le (q : ℕ) : A q ≤ q := by
  have := width_partition q
  unfold A
  omega

theorem active_lower (q : ℕ) : q ≤ (active q).card + A q := by
  let done := (range q).filter (fun r => ¬ q < f q r)
  have sub : done.image (f q) ⊆ (widths q).toFinset := by
    intro p hp
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hp
    obtain ⟨hr,le⟩ := mem_filter.mp hr
    have rl := mem_range.mp hr
    have := lower rl.le
    exact width_mem.mpr ⟨⟨by omega,by omega⟩,outer_iff.mp ⟨r,frozen rl.le (by omega)⟩⟩
  have inj : Set.InjOn (f q) ↑done := by
    intro r hr s hs eq
    exact column_injective (mem_range.mp (mem_filter.mp hr).1).le
      (mem_range.mp (mem_filter.mp hs).1).le eq
  have a := card_le_card sub
  rw [card_image_of_injOn inj,width_card] at a
  have b : (active q).card + done.card = q :=
    (card_filter_add_card_filter_not (s := range q) (fun r => q < f q r)).trans (card_range _)
  unfold A
  omega

theorem row_floor (q : ℕ) : 2*q+1 ≤ D q + A q := by
  have h : (active q).card ≤ D q - (q+1) := by
    have sub : (active q).image (f q) ⊆ Ico (q+1) (D q) := by
      intro p hp
      obtain ⟨r,hr,rfl⟩ := mem_image.mp hp
      obtain ⟨hr,lt⟩ := mem_filter.mp hr
      exact mem_Ico.mpr ⟨lt,diagonal_strict (mem_range.mp hr)⟩
    have inj : Set.InjOn (f q) ↑(active q) := by
      intro r hr s hs eq
      exact column_injective (mem_range.mp (mem_filter.mp hr).1).le
        (mem_range.mp (mem_filter.mp hs).1).le eq
    have le := card_le_card sub
    rwa [card_image_of_injOn inj, Nat.card_Ico] at le
  have := active_lower q
  have := diagonal_gt q
  omega

theorem row_ceiling (q : ℕ) : D q ≤ 2*q+1 := by
  have sub : Ico 1 (D q) ⊆ (range q).image D ∪ (range q).image (f q) := by
    intro p hp
    obtain ⟨pos,lt⟩ := mem_Ico.mp hp
    rw [mem_union]
    by_cases small : p ≤ q
    · rcases openings pos with ⟨r,a⟩ | ⟨t,e⟩
      · exact .inr (mem_image.mpr ⟨r,mem_range.mpr (lt_of_lt_of_le a.1 small),freeze a small⟩)
      · have := diagonal_gt t
        exact .inl (mem_image.mpr ⟨t,mem_range.mpr (by omega),e⟩)
    rcases cover (Nat.le_refl q) (show q < p by omega) lt with ⟨t,tl,e⟩ | ⟨r,rl,e⟩
    · rw [Nat.min_eq_right (by omega : t ≤ q)] at e
      exact .inl (mem_image.mpr ⟨t,mem_range.mpr (by omega),e⟩)
    · exact .inr (mem_image.mpr ⟨r,mem_range.mpr rl,e⟩)
  have le := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add card_image_le card_image_le))
  rw [Nat.card_Ico,card_range] at le
  omega

theorem twice (hk : 0 < k) (q : ℕ) : height k (D q) ≤ 2 * height k q := by
  unfold height
  have := row_ceiling q
  exact_mod_cast (show D q+k ≤ 2*(q+k) by omega)

def delta (c : ℚ) (k q : ℕ) := max (height k (D q) - c * height k q) 0
def E (c : ℚ) (k N : ℕ) := ∑ q ∈ range N, delta c k q * w k q
def extra (a : ℚ) (q : ℕ) := max ((A q:ℚ) - a*q) 0
def Z (a : ℚ) (k N : ℕ) := ∑ q ∈ range N, extra a q * w k q

theorem dnn (c : ℚ) (k q : ℕ) : 0 ≤ delta c k q := le_max_right _ _
theorem enn (a : ℚ) (q : ℕ) : 0 ≤ extra a q := le_max_right _ _
theorem dupper (c : ℚ) (k q : ℕ) :
    height k (D q) - c * height k q ≤ delta c k q := le_max_left _ _
theorem eupper (a : ℚ) (q : ℕ) : (A q:ℚ) - a*q ≤ extra a q := le_max_left _ _

theorem hunit (hk : 0 < k) (q : ℕ) : 1 ≤ height k q := by
  unfold height
  exact_mod_cast (show 1 ≤ q+k by omega)

theorem weighted_exact (hk : 0 < k) (q : ℕ) :
    height k q * w k q = mass k q - w k q := by
  have hp := hpos hk q
  rw [formula hk]
  unfold mass
  field_simp
  ring

theorem budget2 (hk : 0 < k) (N : ℕ) : (k+1:ℚ) * ∑ q ∈ range N, w k q ≤ 2 := by
  have a := mass_budget hk N
  have b : (1:ℚ) ≤ k := by exact_mod_cast hk
  have d : 0 ≤ ∑ q ∈ range N, w k q := sum_nonneg (fun q _ => (wpos hk q).le)
  linarith only [a,mul_le_mul_of_nonneg_right b d]

theorem density_mass (hk : 0 < k) {a : ℚ} (ha : 0 ≤ a) (N : ℕ) :
    (1-a) * L k N - Z a k N - 2 ≤ X k N := by
  have low (q : ℕ) :
      (1-a) * mass k q - extra a q * w k q - (k+1:ℚ)*w k q ≤
        (active q).card * w k q := by
    have h : (q:ℚ) ≤ (active q).card + (A q:ℚ) := by exact_mod_cast active_lower q
    have h' : (1-a) * height k q - extra a q - k ≤ (active q).card := by
      unfold height
      linarith only [h,eupper a q,mul_nonneg ha (Nat.cast_nonneg (α:=ℚ) k)]
    have h'' := mul_le_mul_of_nonneg_right h' (wpos hk q).le
    have eq := congrArg (fun x : ℚ => (1-a)*x) (weighted_exact hk q)
    linarith only [h'',eq,mul_nonneg ha (wpos hk q).le]
  have h := sum_le_sum (s := range N) (fun q _ => low q)
  rw [sum_sub_distrib,sum_sub_distrib,←mul_sum,←mul_sum,←slots_count] at h
  unfold L Z
  linarith only [h,budget2 hk N,slot_budget hk N]

end
end Chomp.Scale
