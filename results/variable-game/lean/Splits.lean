import Moves

namespace Ostrowski.Rules
open Move
variable {r : Rules} {x : Board} {i j : Nat} {m : Move} {ms : List Move}

theorem commute (r : Rules) (x : Board) (m n : Move) :
    r.step (r.step x m) n = r.step (r.step x n) m := by
  funext u
  unfold step
  omega

theorem disjoint_step {n : Move} (a : r.Enabled x m) (b : r.Enabled x n)
    (dis : ∀ u, r.need m u = 0 ∨ r.need n u = 0) : r.Enabled (r.step x m) n := by
  refine ⟨b.1, fun u => ?_⟩
  have := b.2 u
  have := a.2 u
  have := r.give_nonneg m u
  unfold step change
  specialize dis u
  omega

theorem swap {n : Move} (a : r.Enabled x m) (b : r.Enabled x n)
    (dis : ∀ u, r.need m u = 0 ∨ r.need n u = 0)
    (e : r.Legal x (m :: n :: ms)) : r.Legal x (n :: m :: ms) := by
  rw [Legal, Legal] at e ⊢
  exact ⟨b, disjoint_step b a (fun u => (dis u).symm), by rw [commute]; exact e.2.2⟩

theorem split_raise (x : Board) (j : Nat) (r : Rules) :
    r.step x (split j) (j+1) = x (j+1) + 1 := by
  simp only [step, change, need, give]
  grind

theorem split_rest (x : Board) (j u : Nat) (r : Rules) (h : j ≠ u) :
    x u ≤ r.step x (split j) u := by
  have := r.give_nonneg (split j) u
  simp only [step, change, need, if_neg h]
  omega

def offset (r : Rules) (x : Board) (j t : Nat) : Board :=
  fun u => x u + r.shift (t+1) u - r.shift j u

/-- A consecutive run of splits telescopes. The end is specified even when no
    single combine at its upper end would have been legal at the start. -/
theorem chain (e : r.Enabled x (split j)) (h : j ≤ i)
    (sat : ∀ u, j < u → u ≤ i → r.c u ≤ x u) :
    ∃ zs : List Move, zs.length + j = i+1 ∧
      ∀ ts, r.Legal (r.offset x j i) ts → r.Legal x (zs ++ ts) := by
  induction d : i - j generalizing j x with
  | zero =>
    have : j = i := by omega
    subst i
    refine ⟨[split j], by simp [Nat.add_comm], fun ts ht => ?_⟩
    have aux : r.offset x j j = r.step x (split j) := by
      funext u
      simp only [offset, step, difference]
      omega
    rw [aux] at ht
    exact (show r.Legal x (split j :: ts) from by rw [Legal]; exact ⟨e, ht⟩)
  | succ n ih =>
    have nxt : r.Enabled (r.step x (split j)) (split (j+1)) := by
      apply can_split e.after
      rw [split_raise]
      have := sat (j+1) (by omega) (by omega)
      omega
    obtain ⟨zs, hz, p⟩ := ih nxt (by omega) (by
      intro u hu le
      exact Int.le_trans (sat u (by omega) le) (split_rest _ _ _ _ (by omega))) (by omega)
    refine ⟨split j :: zs, by simp only [List.length_cons]; omega, fun ts ht => ?_⟩
    have eq : r.offset (r.step x (split j)) (j+1) i = r.offset x j i := by
      funext u
      simp only [offset, step, difference]
      omega
    rw [List.cons_append, Legal]
    exact ⟨e, p ts (eq.symm ▸ ht)⟩

/-- If a combine consumes from an enabled split, replace the combine by
    a strictly longer sequence with the same output. -/
theorem no_touch (h : r.Best x (combine i :: ms)) (e : r.Enabled x (split j)) :
    r.need (combine i) j = 0 := by
  have ci := h.head
  have hi : 0 < i := Nat.pos_of_ne_zero (fun eq => ci.1 (by rw [eq]))
  have w : ∀ u, r.window i u ≤ x u := ci.2
  by_cases zero : r.need (combine i) j = 0
  · exact zero
  simp only [need, window] at zero
  have hj : j ≤ i ∧ i ≤ j + 1 := by grind
  obtain ⟨zs, len, pass⟩ := chain e hj.1 (i := i) (by
    intro u hu le
    have ui : u = i := by omega
    subst u
    have := w i
    unfold window at this
    grind)
  have tail := h.tail.1
  have pp : place i = combine i := if_neg (by omega)
  cases j with
  | zero =>
    have eq : r.offset x 0 i = r.step x (combine i) := by
      funext u
      simp [offset, shift, pp, step]
    rw [eq] at pass
    have bad := h.2 _ (pass _ tail)
    simp only [List.length_append, List.length_cons] at bad
    omega
  | succ t =>
    have y : r.step (r.offset x (t+1) i) (place t) = r.step x (combine i) := by
      funext u
      simp only [offset, shift, pp, step]
      omega
    have last : r.Enabled (r.offset x (t+1) i) (place t) := by
      refine ⟨place_ok _, fun u => ?_⟩
      have nn := ci.after u
      have low : r.give (place t) u ≤ r.step x (combine i) u := by
        rw [place_give]
        split
        · subst u
          have hh := e.high
          have := r.hc (t+1)
          simp only [step, change, need, window, give]
          grind
        · exact nn
      rw [← y] at low
      unfold step change at low
      omega
    have ok : r.Legal (r.offset x (t+1) i) (place t :: ms) := by
      rw [Legal, y]
      exact ⟨last, tail⟩
    have bad := h.2 _ (pass _ ok)
    simp only [List.length_append, List.length_cons] at bad
    omega

/-- An arbitrary enabled split can be brought to the front, preserving every
    move of a given longest game. -/
theorem split_front (h : r.Best x ms) (e : r.Enabled x (split j)) :
    ∃ zs, ms.Perm (split j :: zs) ∧ r.Best x (split j :: zs) := by
  induction ms generalizing x with
  | nil =>
    have bad := h.2 [split j] (by rw [Legal, Legal]; exact ⟨e, trivial⟩)
    simp at bad
  | cons m ms ih =>
    by_cases same : m = split j
    · subst m
      exact ⟨ms, .refl _, h⟩
    have off : r.need m j = 0 := by
      cases m with
      | combine t => exact no_touch h e
      | split t => simp_all [need]
    have dis : ∀ u, r.need m u = 0 ∨ r.need (split j) u = 0 := by
      intro u
      by_cases eu : j = u
      · exact .inl (eu ▸ off)
      · exact .inr (if_neg eu)
    obtain ⟨zs, p, b⟩ := ih h.tail (disjoint_step h.head e dis)
    have perm := (p.cons m).trans (List.Perm.swap (split j) m zs)
    refine ⟨m :: zs, perm, h.reorder perm (swap h.head e dis ?_)⟩
    rw [Legal]
    exact ⟨h.head, b.1⟩

end Ostrowski.Rules
