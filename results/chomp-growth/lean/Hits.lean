import MassBounds

/-! Translate both weighted excess estimates into lower bounds on
harmonic sums over the indicated sets of indices. -/

namespace Chomp.Scale
open Finset
open scoped Classical
noncomputable section

def High (K q : ℕ) : Prop := 1621*q+K < 1000*D q
def Many (K q : ℕ) : Prop := 191*q+K < 500*A q
def hits (P : ℕ → Prop) (k N : ℕ) := ∑ q ∈ (range N).filter P, mass k q
def count (P : ℕ → Prop) (N : ℕ) := ((range N).filter P).card

variable {k K : ℕ}

theorem few_starts (q : ℕ) : 2*A q ≤ q := by
  have sub : range ((q+1)/2) ⊆ (small q).toFinset := by
    intro i hi
    have il := mem_range.mp hi
    have := row_ceiling i
    rw [List.mem_toFinset]
    exact mem_select.mpr ⟨List.mem_range.mpr (by omega),by omega⟩
  have h := card_le_card sub
  have dist : (small q).Nodup := distinct_select List.nodup_range
  rw [card_range,List.toFinset_card_of_nodup dist,middle_count] at h
  unfold A
  have := width_partition q
  omega

theorem high_cost (hk : 0 < k) (cut : K ≤ k) (q : ℕ) :
    delta C k q * w k q ≤ 379/1000 * (if High K q then mass k q else 0) := by
  have p := hpos hk q
  by_cases e : High K q
  · rw [if_pos e]
    have u : delta C k q ≤ 379/1000 * height k q := by
      unfold delta C
      exact max_le (by linarith only [twice hk q]) (by positivity)
    linarith only [mul_le_mul_of_nonneg_right u (wpos hk q).le,weighted_age hk q]
  rw [if_neg e]
  have h : (1000:ℚ) * D q ≤ 1621 * q + k := by
    unfold High at e
    exact_mod_cast (show 1000*D q ≤ 1621*q+k by omega)
  have v : height k (D q) - C * height k q ≤ 0 := by
    unfold C height
    linarith only [h,Nat.cast_nonneg (α:=ℚ) k]
  simp [delta,max_eq_right v]

theorem many_cost (hk : 0 < k) (cut : K ≤ k) (q : ℕ) :
    extra alpha q * w k q ≤
      118/1000 * (if Many K q then mass k q else 0) + (k:ℚ)/500 * w k q := by
  have p := hpos hk q
  have wp := wpos hk q
  by_cases e : Many K q
  · rw [if_pos e]
    have h : 2*(A q:ℚ) ≤ q := by exact_mod_cast few_starts q
    have u : extra alpha q ≤ 118/1000 * height k q := by
      unfold extra alpha
      refine max_le ?_ (by positivity)
      unfold height
      linarith only [h,Nat.cast_nonneg (α:=ℚ) k]
    have z : 0 ≤ (k:ℚ)/500 * w k q := by positivity
    linarith only [mul_le_mul_of_nonneg_right u wp.le,weighted_age hk q,z]
  rw [if_neg e, mul_zero,zero_add]
  have h : (500:ℚ) * A q ≤ 191 * q + k := by
    unfold Many at e
    exact_mod_cast (show 500*A q ≤ 191*q+k by omega)
  apply mul_le_mul_of_nonneg_right _ wp.le
  unfold extra alpha
  exact max_le (by linarith only [h]) (by positivity)

theorem high_hits (hk : 0 < k) (cut : K ≤ k) (N : ℕ) :
    L k N ≤ 62535 * hits (High K) k N + 82500 := by
  have h := sum_le_sum (s := range N) (fun q _ => high_cost hk cut q)
  rw [←mul_sum,←sum_filter] at h
  have e := diagonal_mass hk N
  unfold E at e
  unfold hits
  linarith only [h,e]

theorem many_hits (hk : 0 < k) (cut : K ≤ k) (N : ℕ) :
    L k N ≤ 2950 * hits (Many K) k N + 50050 := by
  have h := sum_le_sum (s := range N) (fun q _ => many_cost hk cut q)
  rw [sum_add_distrib,←mul_sum,←sum_filter,←mul_sum] at h
  have e := start_mass hk N
  unfold Z at e
  unfold hits
  linarith only [h,e,mass_budget hk N]

theorem count_bound (hk : 0 < k) (P : ℕ → Prop) (N : ℕ) :
    (k:ℚ) * hits P k N ≤ (count P N:ℚ) := by
  unfold hits count
  rw [mul_sum]
  calc
    _ ≤ ∑ _q ∈ (range N).filter P, (1:ℚ) := by
      apply sum_le_sum
      intro q _
      have := hpos hk q
      unfold mass
      field_simp
      unfold height
      linarith [Nat.cast_nonneg (α:=ℚ) q]
    _ = _ := by simp

end
end Chomp.Scale
