import Deletion

/-!
Local tests on consecutive starts. An inversion would require at least
two distinct earlier rows which booked the larger label and missed the smaller.
-/
namespace Chomp.Scale
open Finset
open scoped Classical
noncomputable section
variable {x y r s t : ℕ}

theorem rank_rises (b : Start y s) (h : x < y) : A x < A y := by
  have := start_rank b
  have := A_mono (show x ≤ y-1 by omega)
  omega

theorem adjacent_hits (a : Start x r) (b : Start y s) (h : x < y)
    (step : A y = A x+1) : hitsAt (y-1) x = oldHits x := by
  refine le_antisymm ?_ (more_hits h)
  unfold oldHits hitsAt
  apply card_le_card
  intro j hj
  obtain ⟨hj,hf⟩ := mem_inter.mp hj
  obtain ⟨v,l,e⟩ := fixed_mem.mp hf
  have jr := mem_range.mp (before a hj)
  have vx : v < x := by
    rcases lt_trichotomy v x with z | z | z
    · exact z
    · subst v; have := start_unique a e;omega
    · have := rank_rises e z
      have := rank_rises b (show v < y by omega)
      omega
  exact mem_inter.mpr ⟨hj,fixed_mem.mpr ⟨v,by omega,e⟩⟩

theorem next_test (a : Start x r) (b : Start y s) (h : x < y)
    (step : A y = A x+1) : s < r ↔ oldHits x + 2 ≤ oldHits y := by
  rw [crossing a b h,adjacent_hits a b h step]
  omega

/-- With x smaller, a skipped row used y before its start and never hosted x.
In an inversion every such row already froze strictly before width x. -/
theorem skipped_early (a : Start x r) (b : Start y s) (inv : s < r) :
    hosts y \ hosts x ⊆ fixedRows (x-1) := by
  intro j hj
  obtain ⟨hy,nx⟩ := mem_sdiff.mp hj
  have jr := lt_trans (mem_range.mp (before b hy)) inv
  have := a.1
  rcases prebook a jr with k | ⟨q,v,u,e⟩
  · exact fixed_mem.mpr ⟨_,by omega,frozen (show j ≤ x by omega) k.le⟩
  exact False.elim (nx (hosts_mem.mpr ⟨q,u,v.le,e⟩))

theorem skipped_many (a : Start x r) (b : Start y s) (h : x < y) (inv : s < r) :
    A y + 1 ≤ A x + ((hosts y \ hosts x) ∩ fixedRows (x-1)).card := by
  rw [inter_eq_left.mpr (skipped_early a b inv)]
  have sy : s ∉ hosts y := fun hs => Nat.lt_irrefl s (mem_range.mp (before b hs))
  have sx : s ∈ hosts x := by
    have := a.1
    rcases prebook a inv with k | ⟨q,v,u,e⟩
    · exact False.elim (not_fixed b h (fixed_mem.mpr ⟨_,k.le,
        frozen (show s ≤ x by omega) k.le⟩))
    exact hosts_mem.mpr ⟨q,u,v.le,e⟩
  have pos := card_pos.mpr (show (hosts x \ hosts y).Nonempty from
    ⟨s,mem_sdiff.mpr ⟨sx,sy⟩⟩)
  have ax := card_sdiff_add_card_inter (hosts x) (hosts y)
  have ay := card_sdiff_add_card_inter (hosts y) (hosts x)
  rw [hosts_card a] at ax
  rw [hosts_card b, inter_comm] at ay
  omega

theorem two_skips (a : Start x r) (b : Start y s) (h : x < y) (inv : s < r) :
    2 ≤ ((hosts y \ hosts x) ∩ fixedRows (x-1)).card := by
  have := skipped_many a b h inv
  have := rank_rises b h
  omega

theorem adjacent_criterion :
    (∀ x y r s, Start x r → Start y s → x < y → r < s) ↔
    (∀ x y, Outer x → Outer y → x < y → A y = A x+1 → oldHits y ≤ oldHits x+1) := by
  rw [order_criterion]
  constructor
  · intro all x y ax ay lt step
    have := all x y ax ay lt
    omega
  · intro loc x y ax ay lt
    induction y using Nat.strong_induction_on with
    | h y ih =>
      obtain ⟨s,b⟩ := ay
      have inc := rank_rises b lt
      by_cases eq : A y = A x + 1
      · have := loc x y ax ⟨s,b⟩ lt eq
        omega
      have less := start_rank b
      have high : A x < A (y-1) := by omega
      have mem : ((widths (y-1)).toFinset).Nonempty := by
        rw [← card_pos,width_card]
        exact Nat.lt_of_le_of_lt (Nat.zero_le _) high
      let z := ((widths (y-1)).toFinset).max' mem
      have mz : z ∈ (widths (y-1)).toFinset := max'_mem _ _
      have zz := width_mem.mp mz
      have zy : z < y := by omega
      have sub : (widths (y-1)).toFinset ⊆ (widths z).toFinset := by
        intro j hj
        have le : j ≤ z := le_max' _ _ hj
        have e := width_mem.mp hj
        exact width_mem.mpr ⟨⟨e.1.1,by omega⟩,e.2⟩
      have rev : A (y-1) ≤ A z := by
        have := card_le_card sub
        rw [width_card,width_card] at this
        exact this
      have := A_mono (show z ≤ y-1 by omega)
      have xz : x < z := by
        by_contra bad
        have := A_mono (show z ≤ x by omega)
        omega
      have az := outer_iff.mpr zz.2
      have one := ih z zy az xz
      have two := loc z y az ⟨s,b⟩ zy (by omega)
      omega

end
end Chomp.Scale
