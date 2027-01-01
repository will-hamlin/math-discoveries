import Game
import Finite

/-!
Reproof of results of Erez Sheiner, arXiv:2605.23837v2, §§3–4.
The interval argument counts an extra row at the missing column.
This also covers the endpoint q = r.
-/

namespace Chomp

variable {p q r s t u v k b : Nat}

theorem column_injective (hr : r ≤ q) (hs : s ≤ q) (h : f q r = f q s) :
    r = s := by
  by_cases a : r < s
  · exact False.elim (column_distinct a hs h)
  by_cases a : s < r
  · exact False.elim (column_distinct a hr h.symm)
  omega

/-- If a column maximum were above the diagonal in the displayed table,
all later rows in that column would fit into one too few earlier cells. -/
theorem diagonal_max (hr : r ≤ q) : f q r ≤ D q := by
  obtain ⟨b, hb, m⟩ := max_index (f q) q
  by_cases e : b = q
  · subst b
    exact m r hr
  have impossible : (q + 1) - (b + 1) ≤ q - (b + 1) := by
    apply interval_bound (fun i j => f j b = f q i)
    · intro i hi hi'
      have a := lower (show i ≤ q by omega)
      have z := column_distinct (show b < i by omega) (show i ≤ q by omega)
      have l := m i (by omega)
      rcases cover hb (show b < f q i by omega) (by omega) with
        ⟨t, ht, h⟩ | ⟨s, hs, h⟩
      · have lt : b < t := by
          by_cases le : t ≤ b
          · rw [Nat.min_eq_right le] at h
            exact False.elim (no_earlier_diagonal (show i ≤ q by omega) rfl
              (show t ≤ i by omega) (by omega) h)
          omega
        rw [Nat.min_eq_left (Nat.le_of_lt lt)] at h
        exact ⟨t, by omega, by omega, h⟩
      · exact False.elim (column_distinct (show s < i by omega) (by omega : i ≤ q) h)
    · intro i j y _ hi _ hj _ _ a b'
      exact column_injective (by omega : i ≤ q) (by omega : j ≤ q) (a.symm.trans b')
  omega

theorem diagonal_strict (hr : r < q) : f q r < D q := by
  have h := diagonal_max (Nat.le_of_lt hr)
  have g : f q r ≠ D q := column_distinct hr (Nat.le_refl q)
  omega

def Start (p r : Nat) : Prop := r < p ∧ f p r = p
def Outer (p : Nat) : Prop := ∃ r, Start p r
def Middle (p : Nat) : Prop := ∃ q, D q = p

theorem start_iff (hp : 0 < p) (hr : r ≤ p) : Start p r ↔ Losing p p r := by
  rw [losing_iff hp (Nat.le_refl p) hr]
  exact ⟨fun h => h.2, fun h => ⟨by have := lower hr; omega, h⟩⟩

theorem freeze (a : Start p r) (le : p ≤ q) : f q r = p := by
  obtain ⟨hr, h⟩ := a
  have l := board (Nat.le_of_lt hr) (Nat.le_refl p) h
  exact value (by omega : r ≤ q) ⟨by omega, by
    rw [Nat.min_eq_right le, Nat.min_eq_left (Nat.le_of_lt hr)]; exact l⟩

theorem frozen (a : r ≤ q) (le : f q r ≤ q) : Start (f q r) r := by
  have hr := lower a
  have l := encoded_board a rfl
  rw [Nat.min_eq_right le] at l
  exact (start_iff (by omega) (Nat.le_of_lt hr)).mpr l

theorem start_unique (a : Start p r) (b' : Start p s) : r = s :=
  column_injective (Nat.le_of_lt a.1) (Nat.le_of_lt b'.1) (a.2.trans b'.2.symm)

/-- When p occurs later in a row but fails to occur above (k,r), the
cell at (k,r) lies strictly between k and p. -/
theorem gap (hr : r ≤ k) (lt : k < q) (hq : q ≤ p) (h : f q r = p)
    (hole : ∀ b < r, f k b ≠ p) : k < f k r ∧ f k r < p := by
  have l : k < f k r := by
    by_cases le : f k r ≤ k
    · have := freeze (frozen hr le) (show f k r ≤ q by omega)
      omega
    omega
  have z := row_distinct hr lt hq h
  by_cases u : p < f k r
  · rcases cover hr (by omega : r < p) u with ⟨t, ht, a⟩ | ⟨b, hb, a⟩
    · have bad := second (board (by omega : r ≤ q) hq h) (show t < q by omega)
      exact False.elim (bad (board (by omega) (by omega) a))
    · exact False.elim (hole b hb a)
  omega

/-- The start forces an earlier occurrence of p in every column from r
through p−1. Otherwise one more row than available values fits in (k,p). -/
theorem propagation (a : Start p r) (hr : r ≤ q) (lt : q < p) :
    ∃ b < r, f q b = p := by
  classical
  by_cases z : ∃ b < r, f q b = p
  · exact z
  let missing (k : Nat) := r ≤ k ∧ k < p ∧ ∀ b < r, f k b ≠ p
  have mq : missing q := ⟨hr, lt, fun b hb eq => z ⟨b, hb, eq⟩⟩
  obtain ⟨k, _, ⟨rk, kp, hole⟩, last⟩ :=
    greatest missing p ⟨q, by omega, mq⟩
  have many : (p + 1) - (k + 1) ≤ p - (k + 1) := by
    apply interval_bound (fun i y => ∃ b ≤ r, f i b = p ∧ f k b = y)
    · intro i lo hi
      by_cases same : i = p
      · subst i
        have h := gap rk kp (Nat.le_refl p) a.2 hole
        -- Give the extra place i=p to row r, whose occurrence is at p.
        exact ⟨f k r, by omega, h.2, r, by omega, a.2, rfl⟩
      have ex : ∃ b < r, f i b = p := by
        by_cases yes : ∃ b < r, f i b = p
        · exact yes
        have := last i (by omega) ⟨by omega, by omega, fun b hb h => yes ⟨b, hb, h⟩⟩
        omega
      obtain ⟨b, hb, hit⟩ := ex
      have h := gap (show b ≤ k by omega) (show k < i by omega) (show i ≤ p by omega) hit
        (fun t ht => hole t (by omega))
      exact ⟨f k b, by omega, h.2, b, by omega, hit, rfl⟩
    · intro i j y il iu jl ju _ _ hi hj
      obtain ⟨b, hb, ib, yb⟩ := hi
      obtain ⟨c, hc, jc, yc⟩ := hj
      have eq := column_injective (by omega : b ≤ k) (by omega : c ≤ k) (yb.trans yc.symm)
      subst c
      by_cases ij : i < j
      · exact False.elim (row_distinct (show b ≤ i by omega) ij (show j ≤ p by omega) jc ib)
      by_cases ji : j < i
      · exact False.elim (row_distinct (show b ≤ j by omega) ji (show i ≤ p by omega) ib jc)
      omega
  omega

theorem exclusive (op : Outer p) : ¬ Middle p := by
  obtain ⟨r, a⟩ := op
  rintro ⟨q, h⟩
  have d := diagonal_gt q
  have rp := a.1
  by_cases le : q ≤ r
  · exact no_earlier_diagonal (Nat.le_of_lt rp) a.2 le (by omega) h
  obtain ⟨b, hb, hit⟩ := propagation a (by omega : r ≤ q) (by omega)
  have := diagonal_strict (show b < q by omega)
  omega

theorem openings (hp : 0 < p) : Outer p ∨ Middle p := by
  rcases reply (rectangle hp) with
    ⟨t, ht, lt, a⟩ | ⟨t, lt, a⟩ | ⟨t, lt, a⟩
  · rw [Nat.min_eq_right (Nat.le_of_lt lt)] at a
    exact False.elim (rectangle ht a)
  · rw [Nat.min_eq_right (Nat.le_of_lt lt)] at a
    exact .inr ⟨t, (losing_iff hp (Nat.le_of_lt lt) (Nat.le_refl t)).mp a⟩
  · exact .inl ⟨t, (start_iff hp (Nat.le_of_lt lt)).mpr a⟩

end Chomp
