import Sources

/-!
Delete the rows that froze earlier. Among the remaining rows a start has
a prescribed zero-based index. The computation counts only entries of deleted
rows and does not require that starts come in increasing row order.
-/

namespace Chomp.Scale
open Finset
open scoped Classical
noncomputable section

variable {p q r s t x y z : ℕ}

/-- Rows of index less than r that have not frozen by width t. -/
def unused (t r : ℕ) := range r \ fixedRows t

/-- Rows frozen by width t that used label x before column x. -/
def hitsAt (t x : ℕ) := (hosts x ∩ fixedRows t).card

def oldHits (x : ℕ) := hitsAt (x-1) x

theorem fixed_mono (h : x ≤ y) : fixedRows x ⊆ fixedRows y := by
  intro r hr
  obtain ⟨v,b,a⟩ := fixed_mem.mp hr
  exact fixed_mem.mpr ⟨v,b.trans h,a⟩

theorem not_fixed (a : Start x r) (lt : t < x) : r ∉ fixedRows t := by
  intro h
  obtain ⟨v,b,e⟩ := fixed_mem.mp h
  have := start_injective a e
  omega

theorem index_lt (h : r < s) (a : r ∉ fixedRows t) :
    (unused t r).card < (unused t s).card := by
  apply card_lt_card
  refine ⟨sdiff_subset_sdiff (range_mono h.le) (Subset.refl _),?_⟩
  intro sub
  have g := sub (show r ∈ unused t s from mem_sdiff.mpr ⟨mem_range.mpr h,a⟩)
  exact (Nat.lt_irrefl r) (mem_range.mp (mem_sdiff.mp g).1)

theorem free_iff (a : Start x r) (le : x-1 ≤ t) :
    hosts x \ fixedRows t = unused t r := by
  ext b
  rw [unused,mem_sdiff,mem_sdiff]
  refine ⟨fun h => ⟨before a h.1,h.2⟩,fun h => ⟨?_,h.2⟩⟩
  have br := mem_range.mp h.1
  have := a.1
  rcases prebook a br with k | ⟨q,v,u,e⟩
  · exact False.elim (h.2 (fixed_mem.mpr ⟨_,by omega,
      frozen (show b ≤ x by omega) k.le⟩))
  exact hosts_mem.mpr ⟨q,u,v.le,e⟩

theorem index_at (a : Start x r) (le : x-1 ≤ t) :
    (unused t r).card + hitsAt t x = A x := by
  rw [← free_iff a le, hitsAt, card_sdiff_add_card_inter, hosts_card a]

theorem index_rule (a : Start x r) :
    (unused (x-1) r).card + oldHits x = A x :=
  index_at a le_rfl

theorem recover (w : Outer x) :
    Start x r ↔ r ∉ fixedRows (x-1) ∧ (unused (x-1) r).card + oldHits x = A x := by
  constructor
  · intro a
    exact ⟨not_fixed a (by have := a.1; omega),index_rule a⟩
  rintro ⟨n,b⟩
  obtain ⟨s,a⟩ := w
  have e := index_rule a
  rcases lt_trichotomy r s with l | l | l
  · have z := index_lt l n
    omega
  · exact l.symm ▸ a
  · have z := index_lt (t := x-1) l (not_fixed a (by have := a.1; omega))
    omega

/-- A strict test for inversion, using only the rows frozen before y. -/
theorem crossing (a : Start x r) (b : Start y s) (h : x < y) :
    s < r ↔ A y + hitsAt (y-1) x < A x + oldHits y := by
  have u := index_at (t := y-1) a (by omega)
  have v := index_rule b
  constructor
  · intro lt
    have d := index_lt (t := y-1) lt (not_fixed b (by omega))
    omega
  · intro k
    by_contra bad
    have sub : unused (y-1) r ⊆ unused (y-1) s :=
      sdiff_subset_sdiff (range_mono (by omega)) (Subset.refl _)
    have := card_le_card sub
    omega

theorem more_hits (h : x < y) : oldHits x ≤ hitsAt (y-1) x :=
  card_le_card (inter_subset_inter (Subset.refl (hosts x))
    (fixed_mono (show x-1 ≤ y-1 by omega)))

theorem pair_test (a : Start x r) (b : Start y s) (h : x < y)
    (g : A x + oldHits y ≤ A y + oldHits x) : r < s := by
  have z := more_hits h
  have e := crossing a b h
  by_cases same : r = s
  · subst s
    have := start_injective a b
    omega
  omega

/-- All earlier starts lie in earlier rows exactly when the old-hit count
never rises faster than start rank. No order assumption is used in recover. -/
theorem order_criterion :
    (∀ x y r s, Start x r → Start y s → x < y → r < s) ↔
    (∀ x y, Outer x → Outer y → x < y → A x + oldHits y ≤ A y + oldHits x) := by
  constructor
  · rintro order x y ⟨r,a⟩ ⟨s,b⟩ l
    have le : hitsAt (y-1) x ≤ oldHits x := by
      unfold oldHits hitsAt
      apply card_le_card
      intro j hj
      obtain ⟨hj,hf⟩ := mem_inter.mp hj
      obtain ⟨v,_,e⟩ := fixed_mem.mp hf
      have jr := mem_range.mp (before a hj)
      have vx : v < x := by
        rcases lt_trichotomy v x with h | h | h
        · exact h
        · subst v; have := start_unique a e;omega
        · have := order x v r j a e h;omega
      exact mem_inter.mpr ⟨hj,fixed_mem.mpr ⟨v,by omega,e⟩⟩
    have := (crossing a b l).not.mp (not_lt.mpr (order x y r s a b l).le)
    omega
  · intro rule x y r s a b h
    exact pair_test a b h (rule x y ⟨r,a⟩ ⟨s,b⟩ h)

end
end Chomp.Scale
