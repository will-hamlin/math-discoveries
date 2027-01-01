import Four
import Counting

/-! Garg (2026), version 2, §8, question 1. -/

namespace Four
open PrefixCount
open scoped Classical

variable {a b c d lo hi : Nat}

/-- The two-row strategy. After any safe bite, reconstruct a difference
of one between the lengths. The base board is the poison by itself. -/
theorem staircase (n : Nat) : Losing (n+1) n 0 0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [Losing]
    refine ⟨fun t pos lt h => ?_, fun t lt h => ?_,
      fun t lt => by omega, fun t lt => by omega⟩
    · simp only [Nat.min_eq_right (show t ≤ n by omega), Nat.zero_min] at h
      have bad := second h (show t-1 < t by omega)
      simp only [Nat.zero_min] at bad
      have hit := ih (t-1) (by omega)
      rw [show t-1+1 = t by omega] at hit
      exact bad hit
    · simp only [Nat.zero_min] at h
      have bad := first h (show 0 < t+1 by omega) (by omega)
      simp only [Nat.min_eq_left (show t ≤ t+1 by omega), Nat.zero_min] at bad
      exact bad (ih t lt)

/-- A single safe move takes every proposed extension to the staircase. -/
theorem never_extends (n : Nat) (pos : 0 < c) : ¬ Extends (n+1) n c := by
  rintro ⟨d, _, h⟩
  have bad := third h pos
  rw [Nat.min_zero] at bad
  exact bad (staircase n)

theorem all_large (N : Nat) :
    ∃ a b c : Nat, N < c ∧ c < b ∧ b < a ∧ ¬ Extends a b c :=
  ⟨N+3, N+2, N+1, by omega, by omega, by omega, never_extends (N+2) (by omega)⟩

theorem gap_one (hc : 0 < c) (h : Losing a b c d) : b + 1 ≠ a := by
  rintro rfl
  have bad := third h hc
  rw [Nat.min_zero] at bad
  exact bad (staircase b)

/-- The transpose of the two-row board (4,3) rules out d = 1. -/
theorem omit_one (ha : 3 ≤ a) (cb : c ≤ b) (hc : 2 ≤ c) :
    ¬ Losing a b c 1 := by
  intro h
  have bad := first h (show 0 < 2 by omega) (by omega)
  rw [Nat.min_eq_right (by omega : 2 ≤ b), Nat.min_eq_right hc,
    Nat.min_eq_left (by omega : 1 ≤ 2)] at bad
  exact bad seven

theorem two_one : Losing 2 2 1 0 := small (by decide) (by decide +kernel)
theorem small_hook : Losing 3 1 1 0 := small (by decide) (by decide +kernel)
theorem small_square : Losing 3 3 1 1 := small (by decide) (by decide +kernel)

theorem omit_zero (ha : 4 ≤ a) (hb : 1 ≤ b) : ¬ Losing a b 1 0 := by
  intro h
  by_cases e : b = 1
  · subst b
    exact first h (show 0 < 3 by decide) (by omega) small_hook
  have bad := first h (show 0 < 2 by decide) (by omega)
  rw [Nat.min_eq_right (show 2 ≤ b by omega)] at bad
  exact bad two_one

theorem no_three : ¬ Extends 3 3 3 := by
  rintro ⟨d, _, h⟩
  by_cases e : d = 0
  · subst d
    exact second h (show 1 < 3 by decide) small_hook
  have bad := third h (show 1 < 3 by decide)
  rw [Nat.min_eq_right (show 1 ≤ d by omega)] at bad
  exact bad small_square

/-- In a fixed third row c, list exactly the b in [lo,hi) that extend. -/
noncomputable def choices (a c lo hi : Nat) : List Nat :=
  (interval lo hi).filter (fun b => decide (Extends a b c))

@[simp] theorem mem_choices :
    b ∈ choices a c lo hi ↔ (lo ≤ b ∧ b < hi) ∧ Extends a b c := by
  simp [choices]

theorem choices_distinct (a c lo hi : Nat) : (choices a c lo hi).Nodup :=
  filter_distinct (distinct_interval lo hi) _

theorem room : (choices a c lo hi).length ≤ hi - lo := by
  have h := List.length_filter_le (fun b => decide (Extends a b c)) (interval lo hi)
  rw [length_interval] at h
  exact h

theorem by_last {ds : List Nat} (cl : c ≤ lo)
    (allowed : ∀ b, lo ≤ b → b < hi → ∀ d ≤ c, Losing a b c d → d ∈ ds) :
    (choices a c lo hi).length ≤ ds.length := by
  apply size_bound (choices_distinct a c lo hi)
    (fun b d => d ≤ c ∧ Losing a b c d)
  · intro b h
    obtain ⟨⟨l, u⟩, d, dc, h⟩ := mem_choices.mp h
    exact ⟨d, allowed b l u d dc h, dc, h⟩
  · intro i hi' j hj d _ u v
    have il := (mem_choices.mp hi').1
    have jl := (mem_choices.mp hj).1
    exact second_unique (by omega) (by omega) u.1 u.2 v.2

/-- Even without the seven-square board, at most c+1 second rows work. -/
theorem baseline (cl : c ≤ lo) : (choices a c lo hi).length ≤ c+1 := by
  have h : (choices a c lo hi).length ≤ (List.range (c+1)).length :=
    by_last cl (fun _ _ _ _ dc _ => List.mem_range.mpr (by omega))
  simpa using h

/-- One of the c+1 options is impossible. -/
theorem by_last_sharp (ha : 3 ≤ a) (cl : c ≤ lo) (cp : 1 ≤ c)
    (extra : 4 ≤ a ∨ 2 ≤ c) : (choices a c lo hi).length ≤ c := by
  by_cases e : c = 1
  · subst c
    have h : (choices a 1 lo hi).length ≤ [1].length := by
      apply by_last cl
      intro b l _ d dc h
      by_cases z : d = 0
      · subst d
        exact False.elim (omit_zero (by omega) (by omega) h)
      simp [show d = 1 by omega]
    simpa using h
  have h : (choices a c lo hi).length ≤ (0 :: interval 2 (c+1)).length := by
    apply by_last cl
    intro b l _ d dc h
    have nd : d ≠ 1 := by
      rintro rfl
      exact omit_one ha (by omega : c ≤ b) (by omega) h
    simp only [List.mem_cons, mem_interval]
    omega
  rw [List.length_cons, length_interval] at h
  omega

/-- The staircase removes b = a−1 from every positive slice. -/
theorem by_second (cp : 1 ≤ c) (ca : c < a) :
    (choices a c c (a+1)).length ≤ a-c := by
  have h : (choices a c c (a+1)).length ≤ (interval c a).length := by
    apply size_bound (choices_distinct a c c (a+1)) (fun b y => min b (a-1) = y)
    · intro b h
      have := (mem_choices.mp h).1
      exact ⟨_, mem_interval.mpr ⟨by omega, by omega⟩, rfl⟩
    · intro i x j y z _ ix jy
      obtain ⟨u, _, _, h⟩ := mem_choices.mp x
      obtain ⟨v, _, _, k⟩ := mem_choices.mp y
      have ni := gap_one cp h
      have nj := gap_one cp k
      omega
  simpa using h

theorem by_second_strict (cp : 1 ≤ c) :
    (choices a c (c+1) a).length ≤ a-1-(c+1) := by
  have h := (choices_distinct a c (c+1) a).length_le_of_subset
    (show choices a c (c+1) a ⊆ interval (c+1) (a-1) from by
      intro i hi
      obtain ⟨u, _, _, l⟩ := mem_choices.mp hi
      have := gap_one cp l
      apply mem_interval.mpr
      omega)
  simpa using h

end Four
