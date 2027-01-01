import Skipped

/-!
Integer formulas without an ordering hypothesis. The record equivalence
compares the two running maxima at every cutoff. The witness theorem bounds
the number of earlier inversions by the rank distance to an actual inversion.
-/
namespace Chomp.Scale
open Finset
open scoped Classical
noncomputable section
variable {r s x y n k : ℕ}

def larger (x r : ℕ) := fixedRows (x-1) \ range r

theorem balance (a : Start x r) :
    r + oldHits x + (larger x r).card + 1 = 2*A x := by
  have one := index_rule a
  have u := card_sdiff_add_card_inter (range r) (fixedRows (x-1))
  have v := card_sdiff_add_card_inter (fixedRows (x-1)) (range r)
  rw [card_range] at u
  rw [inter_comm,fixed_card] at v
  unfold unused at one
  unfold larger
  have := start_rank a
  omega

theorem larger_mem (a : Start x r) :
    s ∈ larger x r ↔ r < s ∧ ∃ y < x, Start y s := by
  have := a.1
  rw [larger,mem_sdiff,mem_range,fixed_mem]
  constructor
  · rintro ⟨⟨y,h,b⟩,k⟩
    have ne : r ≠ s := by
      rintro rfl
      have := start_injective a b
      omega
    exact ⟨by omega,y,by omega,b⟩
  · rintro ⟨l,y,h,b⟩
    exact ⟨⟨y,by omega,b⟩,by omega⟩

theorem record_test (n k : ℕ) :
    (∀ x ≤ n, ∀ r, Start x r → r ≤ k) ↔
    (∀ x ≤ n, Outer x → 2*A x ≤ k + oldHits x + 1) := by
  constructor
  · rintro all x le ⟨r,a⟩
    have rk := all x le r a
    have sub : larger x r ⊆ Ioc r k := by
      intro s hs
      obtain ⟨u,y,h,b⟩ := (larger_mem a).mp hs
      exact mem_Ioc.mpr ⟨u,all y (by omega) s b⟩
    have u := card_le_card sub
    rw [Nat.card_Ioc] at u
    have := balance a
    omega
  · intro all x le r a
    have u := all x le ⟨r,a⟩
    have := balance a
    omega

theorem distant_inversion (a : Start x r) (ne : (larger x r).Nonempty) :
    ∃ y < x, ∃ s > r, Start y s ∧ A y + (larger x r).card ≤ A x ∧
      A x + oldHits y < A y + oldHits x := by
  let choices := (widths (x-1)).toFinset.filter (fun v => r < sourceOf v)
  have nc : choices.Nonempty := by
    obtain ⟨s,hs⟩ := ne
    obtain ⟨lt,y,h,b⟩ := (larger_mem a).mp hs
    have := b.1
    exact ⟨y,mem_filter.mpr ⟨width_mem.mpr ⟨⟨by omega,by omega⟩,
      outer_iff.mp ⟨s,b⟩⟩,by rwa [of_start b]⟩⟩
  let y := choices.min' nc
  have ym : y ∈ choices := min'_mem _ _
  obtain ⟨hy,lt⟩ := mem_filter.mp ym
  obtain ⟨⟨_,up⟩,wh⟩ := width_mem.mp hy
  have b := of_outer (outer_iff.mpr wh)
  have yx : y < x := by have := a.1;omega
  have sub : larger x r ⊆ fixedRows (x-1) \ fixedRows (y-1) := by
    intro t ht
    refine mem_sdiff.mpr ⟨(mem_sdiff.mp ht).1,?_⟩
    intro h
    obtain ⟨v,hv,e⟩ := fixed_mem.mp h
    have tv := ((larger_mem a).mp ht).1
    have := e.1
    have vm : v ∈ choices := mem_filter.mpr ⟨width_mem.mpr
      ⟨⟨by omega,by omega⟩,outer_iff.mp ⟨t,e⟩⟩,by rwa [of_start e]⟩
    have le : y ≤ v := min'_le _ _ vm
    omega
  have u := card_le_card sub
  rw [card_sdiff_of_subset (fixed_mono (by omega)),fixed_card,fixed_card] at u
  have := start_rank a
  have := start_rank b
  have := A_mono yx.le
  refine ⟨y,yx,sourceOf y,lt,b,by omega,?_⟩
  by_contra bad
  have := pair_test b a yx (by omega)
  omega

end
end Chomp.Scale
