import Std

/-!
Three-row Chomp, with the poison at the first square of the first row.
A position has p ≥ q ≥ r and p > 0. A safe bite cuts a row and caps all
subsequent rows. The recursion is on the actual number of remaining squares.
-/

namespace Chomp

def Losing (p q r : Nat) : Prop :=
  (∀ t, 0 < t → t < p → ¬ Losing t (min q t) (min r t)) ∧
  (∀ t, t < q → ¬ Losing p t (min r t)) ∧
  (∀ t, t < r → ¬ Losing p q t)
termination_by p + q + r
decreasing_by all_goals omega

variable {p q r s t u v : Nat}

theorem first (h : Losing p q r) (ht : 0 < t) (lt : t < p) :
    ¬ Losing t (min q t) (min r t) := by
  rw [Losing] at h
  exact h.1 t ht lt

theorem second (h : Losing p q r) (lt : t < q) :
    ¬ Losing p t (min r t) := by
  rw [Losing] at h
  exact h.2.1 t lt

theorem third (h : Losing p q r) (lt : t < r) :
    ¬ Losing p q t := by
  rw [Losing] at h
  exact h.2.2 t lt

theorem reply (h : ¬ Losing p q r) :
    (∃ t, 0 < t ∧ t < p ∧ Losing t (min q t) (min r t)) ∨
    (∃ t, t < q ∧ Losing p t (min r t)) ∨
    (∃ t, t < r ∧ Losing p q t) := by
  classical
  by_cases a : ∃ t, 0 < t ∧ t < p ∧ Losing t (min q t) (min r t)
  · exact .inl a
  by_cases b : ∃ t, t < q ∧ Losing p t (min r t)
  · exact .inr (.inl b)
  by_cases c : ∃ t, t < r ∧ Losing p q t
  · exact .inr (.inr c)
  exfalso
  apply h
  rw [Losing]
  exact ⟨fun t x y z => a ⟨t, x, y, z⟩, fun t y z => b ⟨t, y, z⟩,
    fun t y z => c ⟨t, y, z⟩⟩

/-- Steal any reply to removing the far corner of a full rectangle. -/
theorem rectangle (hp : 0 < p) : ¬ Losing p p p := by
  intro h
  rcases reply (third h (show p - 1 < p by omega)) with
    ⟨t, ht, lt, a⟩ | ⟨t, lt, a⟩ | ⟨t, lt, a⟩
  · rw [show min (p - 1) t = min p t by omega] at a
    exact first h ht lt a
  · rw [show min (p - 1) t = min p t by omega] at a
    exact second h lt a
  · exact third h (by omega) a

/-- Capping permits us to encode a finished row past the end of its board. -/
def Encodes (p q r : Nat) : Prop :=
  0 < p ∧ Losing p (min q p) (min r p)

theorem Encodes.lower (h : Encodes p q r) (hr : r ≤ q) : r < p := by
  by_cases le : p ≤ r
  · have a := h.2
    rw [Nat.min_eq_right (by omega : p ≤ q), Nat.min_eq_right le] at a
    exact False.elim (rectangle h.1 a)
  omega

theorem enc_not_lt (a : Encodes p q r) (b : Encodes u q r) : ¬ p < u := by
  intro h
  have d := first b.2 a.1 h
  rw [show min (min q u) p = min q p by omega,
      show min (min r u) p = min r p by omega] at d
  exact d a.2

theorem unique (a : Encodes p q r) (b : Encodes u q r) : p = u :=
  Nat.le_antisymm (Nat.le_of_not_lt (enc_not_lt b a)) (Nat.le_of_not_lt (enc_not_lt a b))

/-- A finite family of partial functions into the naturals is bounded
on a bounded initial segment. -/
private theorem bounded (A : Nat → Nat → Prop)
    (uniq : ∀ i x y, A i x → A i y → x = y) (n : Nat) :
    ∃ m, ∀ i < n, ∀ x, A i x → x ≤ m := by
  classical
  induction n with
  | zero => exact ⟨0, by intros; omega⟩
  | succ n ih =>
    obtain ⟨m, h⟩ := ih
    by_cases a : ∃ u, A n u
    · obtain ⟨u, hu⟩ := a
      refine ⟨m + u, fun i hi x hx => ?_⟩
      by_cases e : i = n
      · subst i
        have := uniq n x u hx hu
        omega
      · have := h i (by omega) x hx
        omega
    · exact ⟨m, fun i hi x hx => h i
        (by by_cases e : i = n
            · subst i; exact False.elim (a ⟨x, hx⟩)
            · omega) x hx⟩

/-- Make the first row long enough to rule out all replies in the other two
rows. Either this very board loses or it has a losing first-row cut. -/
theorem exists_cell (hr : r ≤ q) : ∃ p, Encodes p q r := by
  obtain ⟨m, hm⟩ := bounded (fun i x => Encodes x i (min r i))
    (fun _ _ _ => unique) q
  obtain ⟨n, hn⟩ := bounded (fun i x => Encodes x q i)
    (fun _ _ _ => unique) r
  let x := q + m + n + 1
  have xq : q < x := by unfold x; omega
  have xp : 0 < x := by omega
  by_cases h : Losing x q r
  · exact ⟨x, xp, by rw [Nat.min_eq_left (by omega : q ≤ x),
      Nat.min_eq_left (by omega : r ≤ x)]; exact h⟩
  rcases reply h with ⟨v, hv, _, a⟩ | ⟨i, hi, a⟩ | ⟨i, hi, a⟩
  · exact ⟨v, hv, a⟩
  · have bad := hm i hi x ⟨xp, by rw [Nat.min_eq_left (by omega : i ≤ x),
        Nat.min_eq_left (by omega : min r i ≤ x)]; exact a⟩
    unfold x at bad
    omega
  · have bad := hn i hi x ⟨xp, by rw [Nat.min_eq_left (by omega : q ≤ x),
        Nat.min_eq_left (by omega : i ≤ x)]; exact a⟩
    unfold x at bad
    omega

noncomputable def f (q r : Nat) : Nat :=
  if h : r ≤ q then Classical.choose (exists_cell h) else 0

theorem cell (hr : r ≤ q) : Encodes (f q r) q r := by
  rw [f, dif_pos hr]
  exact Classical.choose_spec (exists_cell hr)

theorem lower (hr : r ≤ q) : r < f q r := (cell hr).lower hr

theorem value (hr : r ≤ q) (a : Encodes p q r) : f q r = p :=
  unique (cell hr) a

theorem losing_iff (hp : 0 < p) (hq : q ≤ p) (hr : r ≤ q) :
    Losing p q r ↔ f q r = p := by
  have e : Encodes p q r ↔ Losing p q r := by
    simp [Encodes, hp, Nat.min_eq_left hq, Nat.min_eq_left (Nat.le_trans hr hq)]
  exact ⟨fun a => value hr (e.mpr a), fun a => e.mp (a ▸ cell hr)⟩

theorem board (hr : r ≤ q) (hq : q ≤ p) (h : f q r = p) :
    Losing p q r := by
  have := lower hr
  exact (losing_iff (by omega) hq hr).mpr h

theorem encoded_board (hr : r ≤ q) (h : f q r = p) :
    Losing p (min q p) r := by
  have a := cell hr
  rw [h] at a
  have b := a.2
  rw [Nat.min_eq_left (Nat.le_of_lt (a.lower hr))] at b
  exact b

theorem column_distinct (lt : r < s) (hs : s ≤ q) :
    f q r ≠ f q s := by
  intro h
  exact third (encoded_board hs rfl) lt (encoded_board (by omega : r ≤ q) h)

theorem row_distinct (hr : r ≤ t) (lt : t < q) (hq : q ≤ p)
    (big : f q r = p) : f t r ≠ p := by
  intro small
  have bad := second (board (by omega : r ≤ q) hq big) lt
  rw [Nat.min_eq_left hr] at bad
  exact bad (board hr (by omega) small)

noncomputable def D (q : Nat) := f q q

theorem diagonal_gt (q : Nat) : q < D q := lower (Nat.le_refl q)

theorem no_earlier_diagonal (hr : r ≤ q) (h : f q r = p) (ht : t ≤ r)
    (lt : t < q) : D t ≠ p := by
  intro d
  have := lower hr
  have bad := second (encoded_board hr h) (show t < min q p by omega)
  rw [Nat.min_eq_right ht] at bad
  exact bad (board (Nat.le_refl t) (by omega) d)

theorem diagonal_injective (h : D q = D t) : q = t := by
  by_cases a : q < t
  · exact False.elim (no_earlier_diagonal (Nat.le_refl t) rfl (by omega) a h)
  by_cases b : t < q
  · exact False.elim (no_earlier_diagonal (Nat.le_refl q) rfl (by omega) b h.symm)
  omega

/-- Below any encoded value, a smaller value above the row index must
occur as an earlier second-row or third-row reply. -/
theorem cover (hr : r ≤ q) (hl : r < p) (hu : p < f q r) :
    (∃ t < min q p, f t (min r t) = p) ∨ (∃ b < r, f q b = p) := by
  have np : ¬ Losing p (min q p) r := by
    intro a
    have h := value hr (show Encodes p q r from
      ⟨by omega, by rw [Nat.min_eq_left (by omega : r ≤ p)]; exact a⟩)
    omega
  rcases reply np with ⟨t, ht, lt, a⟩ | ⟨t, ht, a⟩ | ⟨b, hb, a⟩
  · rw [show min (min q p) t = min q t by omega] at a
    have e := value hr (show Encodes t q r from ⟨ht, a⟩)
    omega
  · exact .inl ⟨t, ht, (losing_iff (by omega) (by omega) (by omega)).mp a⟩
  · exact .inr ⟨b, hb, value (by omega) ⟨by omega, by
      rw [Nat.min_eq_left (by omega : b ≤ p)]; exact a⟩⟩

end Chomp
