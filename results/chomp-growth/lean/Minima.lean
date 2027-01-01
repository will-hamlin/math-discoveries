import Frequency

/-!
An exact expression for the off-diagonal row minima. This does not assume
the conjectured ordering of the rows in which successive starts occur.
-/
namespace Chomp
open scoped Classical

variable {p q r s t x : Nat}

theorem host_lt (a : Start p s) (hr : r ≤ q) (lt : q < p)
    (h : f q r = p) : r < s := by
  by_cases small : q < s
  · omega
  obtain ⟨i, hi, b⟩ := propagation a (show s ≤ q by omega) lt
  have := column_injective hr (by omega : i ≤ q) (h.trans b.symm)
  omega

theorem row_lower (a : Start p s) (hr : r ≤ q) (h : f q r = p) : r ≤ s := by
  by_cases early : q < p
  · exact Nat.le_of_lt (host_lt a hr early h)
  have := a.1
  have := column_injective hr (by omega : s ≤ q) (h.trans (freeze a (by omega)).symm)
  omega

theorem future_freeze (a : Start p s) : p < D s := by
  obtain ⟨b, hb, hit⟩ := propagation a (Nat.le_refl s) a.1
  have := diagonal_strict hb
  omega

/-- Every earlier row either froze below p already, or used p in an
earlier column. This includes the row-index endpoint of propagation. -/
theorem prebook (a : Start p s) (hr : r < s) :
    f p r < p ∨ ∃ q, r < q ∧ q < p ∧ f q r = p := by
  have := a.1
  have n : f p r ≠ p := fun h =>
    column_distinct hr (Nat.le_of_lt a.1) (h.trans a.2.symm)
  by_cases h : f p r < p
  · exact .inl h
  rcases cover (show r ≤ p by omega) (show r < p by omega) (by omega) with
    ⟨q, lt, eq⟩ | ⟨b, hb, eq⟩
  · by_cases le : q ≤ r
    · rw [Nat.min_eq_right le] at eq
      exact False.elim (exclusive (show Outer p from ⟨s, a⟩) ⟨q, eq⟩)
    rw [Nat.min_eq_left (by omega : r ≤ q)] at eq
    exact .inr ⟨q, by omega, by omega, eq⟩
  · exact False.elim (column_distinct (show b < s by omega)
      (Nat.le_of_lt a.1) (eq.trans a.2.symm))

def RowMin (r p : Nat) : Prop :=
  (∃ q, r < q ∧ f q r = p) ∧ ∀ q, r < q → p ≤ f q r

def FirstLater (r p : Nat) : Prop :=
  (∃ s, r ≤ s ∧ Start p s) ∧ ∀ x s, r ≤ s → Start x s → p ≤ x

theorem row_min_exists (r : Nat) : ∃ p, RowMin r p := by
  suffices h : ∀ x, (∃ q, r < q ∧ f q r = x) → ∃ p, RowMin r p from
    h _ ⟨r+1, by omega, rfl⟩
  intro x
  induction x using Nat.strongRecOn with
  | ind x ih =>
    intro a
    by_cases lt : ∃ q, r < q ∧ f q r < x
    · obtain ⟨q, hr, hl⟩ := lt
      exact ih _ hl ⟨q, hr, rfl⟩
    exact ⟨x, a, fun q hr => Nat.le_of_not_lt (fun h => lt ⟨q, hr, h⟩)⟩

theorem minimum_later (m : RowMin r p) : FirstLater r p := by
  obtain ⟨⟨q, hr, h⟩, low⟩ := m
  have nd : ¬ Middle p := by
    rintro ⟨i, e⟩
    by_cases le : i ≤ r
    · exact no_earlier_diagonal (Nat.le_of_lt hr) h le (by omega) e
    have l := low i (by omega)
    have u := diagonal_strict (show r < i by omega)
    omega
  have pos := lower (Nat.le_of_lt hr)
  obtain ⟨s, a⟩ := (openings (by omega : 0 < p)).resolve_right nd
  refine ⟨⟨s, row_lower a (Nat.le_of_lt hr) h, a⟩, ?_⟩
  intro x b le z
  have lt := z.1
  have u := low x (by omega)
  by_cases eq : r = b
  · subst b
    rw [z.2] at u
    exact u
  rcases prebook z (show r < b by omega) with small | ⟨k, hk, _, ek⟩
  · omega
  have := low k hk
  omega

theorem minimum_iff : RowMin r p ↔ FirstLater r p := by
  refine ⟨minimum_later, fun a => ?_⟩
  obtain ⟨x, m⟩ := row_min_exists r
  obtain ⟨⟨s, le, h⟩, bound⟩ := minimum_later m
  obtain ⟨⟨t, lt, h'⟩, bound'⟩ := a
  have := Nat.le_antisymm (bound p t lt h') (bound' x s le h)
  exact this ▸ m

theorem later_start (r : Nat) : ∃ s p, r ≤ s ∧ Start p s := by
  obtain ⟨p, m⟩ := row_min_exists r
  obtain ⟨s, le, h⟩ := (minimum_later m).1
  exact ⟨s, p, le, h⟩

theorem ordered_iff :
    (∀ p r x s, Start p r → Start x s → r < s → p < x) ↔
    (∀ p r, Start p r → RowMin r p) := by
  constructor
  · intro order p r hr
    apply minimum_iff.mpr
    refine ⟨⟨r, by omega, hr⟩, ?_⟩
    intro x s le hs
    by_cases lt : r < s
    · exact Nat.le_of_lt (order p r x s hr hs lt)
    have eq : r = s := by omega
    subst s
    by_cases small : x < p
    · have u := freeze hs (Nat.le_of_lt small)
      rw [hr.2] at u
      omega
    omega
  · intro h p r x s a b lt
    have := (minimum_later (h p r a)).2 x s (Nat.le_of_lt lt) b
    by_cases e : p = x
    · subst x
      have := start_unique a b
      omega
    omega

end Chomp
