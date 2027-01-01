import Splits

namespace Ostrowski.Rules
open Move
variable {r : Rules} {x : Board} {i j : Nat} {ms : List Move}

def First (r : Rules) (x : Board) (i : Nat) : Prop :=
  r.Enabled x (combine i) ∧ ∀ j, r.Enabled x (combine j) → i ≤ j

theorem Enabled.pos (e : r.Enabled x (combine i)) : 0 < i :=
  Nat.pos_of_ne_zero (fun h => e.1 (by rw [h]))

theorem Enabled.full (e : r.Enabled x (combine i)) : r.c i ≤ x i := by
  have := e.2 i
  simp only [need, window] at this
  grind

theorem can_combine (g : Good x) (hi : 0 < i)
    (top : r.c i ≤ x i) (low : 1 ≤ x (i-1)) : r.Enabled x (combine i) := by
  refine ⟨by simp; omega, fun u => ?_⟩
  have := g u
  simp only [need, window]
  grind

theorem forward (x : Board) (r : Rules) (i : Nat) (h : 0 < i) :
    r.step (r.step x (combine i)) (split (i+1)) = r.step x (combine (i+1)) := by
  funext u
  simp only [step, difference, shift, place, if_neg (Nat.ne_of_gt h), Nat.succ_ne_zero,
    ↓reduceIte]
  omega

theorem rise (x : Board) (r : Rules) (j : Nat) :
    r.step x (combine j) (j+1) = x (j+1) + 1 := by
  simp only [step, change, need, give, window]
  grind

/-- Resolving the upper of two adjacent combines first loses a turn. -/
theorem apart (a : r.Enabled x (combine i))
    (h : r.Best x (combine j :: ms)) (lt : i < j) : i+1 < j := by
  by_cases adj : j = i+1
  · subst j
    have s : r.Enabled (r.step x (combine i)) (split (i+1)) := by
      apply can_split a.after
      rw [rise]
      have := h.head.full
      omega
    have bad := h.2 (combine i :: split (i+1) :: ms) (by
      rw [Legal, Legal, forward x r i a.pos]
      exact ⟨a,s,h.tail.1⟩)
    simp at bad
    omega
  · omega

theorem low_fixed (sep : i + 1 < j) {u : Nat} (hu : u ≤ i) :
    r.step x (combine j) u = x u := by
  simp only [step, change, give, need, window]
  grind

theorem comb_dis (r : Rules) (i j : Nat) (sep : i + 1 < j) :
    ∀ u, r.need (combine j) u = 0 ∨ r.need (combine i) u = 0 := by
  intro u
  simp only [need, window]
  grind

theorem First.preserved (a : r.First x i) (b : r.Enabled x (combine j))
    (sep : i + 1 < j) : r.First (r.step x (combine j)) i := by
  refine ⟨disjoint_step b a.1 (comb_dis r i j sep), fun u hu => ?_⟩
  by_cases lt : u < i
  · apply a.2
    refine ⟨hu.1, fun t => ?_⟩
    by_cases le : t ≤ i
    · have := hu.2 t
      rwa [low_fixed sep le] at this
    · have := b.good t
      simp only [need, window]
      grind
  · omega

theorem stop_rise (q : r.Calm x) (small : x (j+1) < r.c (j+1)) :
    r.Calm (r.step x (combine j)) := by
  intro u
  by_cases eq : u = j+1
  · subst u
    rw [rise]
    omega
  · have := q u
    have := r.need_nonneg (combine j) u
    simp only [step, change, give, if_neg eq]
    omega

theorem next_window (a : r.Enabled x (combine j))
    (sat : r.c (j+1) ≤ x (j+1)) : r.Enabled x (combine (j+1)) := by
  apply can_combine a.good (by omega) sat
  exact Int.le_trans (r.hc j) a.full

def Front (r : Rules) (x : Board) (ms : List Move) (m : Move) : Prop :=
  ∃ zs, ms.Perm (m :: zs) ∧ r.Best x (m :: zs)

theorem pull {m n : Move} (h : r.Best x (m :: ms)) (a : r.Enabled x n)
    (dis : ∀ u, r.need m u = 0 ∨ r.need n u = 0) (fr : r.Front (r.step x m) ms n) :
    r.Front x (m :: ms) n := by
  obtain ⟨zs, p, b⟩ := fr
  have perm := (p.cons m).trans (List.Perm.swap n m zs)
  refine ⟨m :: zs, perm, h.reorder perm (swap h.head a dis ?_)⟩
  rw [Legal]
  exact ⟨h.head, b.1⟩

/-- One distant combine can be followed by a run of splits. Its net effect
    is still a single combine on the original calm board. -/
theorem cascade {j : Nat} {ms : List Move} (q : r.Calm x) (a : r.First x i) (b : r.Enabled x (combine j))
    (sep : i + 1 < j) (h : r.Best (r.step x (combine j)) ms)
    (small : ∀ y (zs : List Move), zs.length ≤ ms.length → r.Calm y → r.First y i →
      r.Best y zs → r.Front y zs (combine i)) :
    r.Front (r.step x (combine j)) ms (combine i) := by
  by_cases sat : r.c (j+1) ≤ x (j+1)
  · have s : r.Enabled (r.step x (combine j)) (split (j+1)) := by
      apply can_split b.after
      rw [rise]
      omega
    obtain ⟨ws, p, t⟩ := split_front h s
    have len := p.length_eq
    rw [List.length_cons] at len
    have u := t.tail
    rw [forward _ _ _ b.pos] at u
    have nxt := cascade q a (next_window b sat) (by omega) u
      (fun y zs hz => small y zs (by omega))
    rw [← forward _ _ _ b.pos] at nxt
    have dis : ∀ u, r.need (split (j+1)) u = 0 ∨ r.need (combine i) u = 0 := by
      intro u
      simp only [need, window]
      grind
    obtain ⟨zs, p', best⟩ := pull t (a.preserved b sep).1 dis nxt
    exact ⟨zs, p.trans p', best⟩
  · exact small _ ms (Nat.le_refl _) (stop_rise q (by omega)) (a.preserved b sep) h
termination_by ms.length
decreasing_by simp only [List.length_cons] at *; omega

theorem least_front {x : Board} {ms : List Move} (q : r.Calm x) (a : r.First x i) (h : r.Best x ms) :
    r.Front x ms (combine i) := by
  cases em : ms with
  | nil =>
    rw [em] at h
    have bad := h.2 [combine i] (by rw [Legal, Legal]; exact ⟨a.1, trivial⟩)
    simp at bad
  | cons m zs =>
    rw [em] at h
    cases m with
    | split j =>
      have := h.head.high
      have := q j
      omega
    | combine j =>
      have le := a.2 j h.head
      by_cases eq : i = j
      · subst j
        exact ⟨zs, .refl _, h⟩
      have sep := apart a.1 h (by omega)
      apply pull h a.1 (comb_dis _ _ _ (by omega))
      apply cascade q a h.head (by omega) h.tail
      intro y ws hw cy fy hy
      exact least_front cy fy hy
termination_by ms.length
decreasing_by subst ms; simp; omega

end Ostrowski.Rules
