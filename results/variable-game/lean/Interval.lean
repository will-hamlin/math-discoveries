import Greedy

namespace Ostrowski.Rules
open Move
variable {r : Rules} {x : Board} {i j b n : Nat} {m : Move} {ms zs : List Move}

theorem cost_one {m : Move} (h : cost m = 1) (e : m ≠ combine 0) :
    m = place (lastBox m) := by
  cases m with
  | split j => cases j <;> simp_all [cost, place, lastBox]
  | combine i => simp_all [place, lastBox]

/-- Move a proper split back past an earlier combine which did not
    produce its input. This remains possible even if the combine
    consumed some coins there. -/
theorem backward (a : r.Enabled x (place i))
    (s : r.Enabled (r.step x (place i)) (split (j+1))) (ne : j ≠ i) :
    r.Enabled x (split (j+1)) ∧ r.Enabled (r.step x (split (j+1))) (place i) := by
  have lo := s.high
  have zero : r.give (place i) (j+1) = 0 := by
    rw [place_give, if_neg (by omega)]
  unfold step change at lo
  rw [zero] at lo
  have nn := r.need_nonneg (place i) (j+1)
  refine ⟨can_split a.good (by omega), a.1, fun u => ?_⟩
  by_cases eq : j+1 = u
  · subst u
    have := r.give_nonneg (split (j+1)) (j+1)
    simp only [step, change, need, ↓reduceIte] at *
    omega
  · exact Int.le_trans (a.2 u) (split_rest _ _ _ _ eq)

theorem contract (a : r.Enabled x (place i))
    (s : r.Enabled (r.step x (place i)) (split (i+1))) :
    r.Enabled x (place (i+1)) ∧
    r.step (r.step x (place i)) (split (i+1)) = r.step x (place (i+1)) := by
  have lo := s.high
  unfold step change at lo
  rw [place_give, if_pos rfl] at lo
  have nn := r.need_nonneg (place i) (i+1)
  refine ⟨up_one a (by omega), ?_⟩
  funext u
  simp only [step, difference, shift]
  omega

/-- Either contract one pair or bring a proper split all the way to the
    beginning. The displaced split need not have been legal initially. -/
theorem shorten_or_front (p : r.Complete x ms) (pos : 0 < extras ms) :
    (∃ ws, r.Complete x ws ∧ ws.length+1 = ms.length) ∨
    (∃ j ws, r.Enabled x (split (j+1)) ∧
      r.Complete (r.step x (split (j+1))) ws ∧ ws.length+1 = ms.length) := by
  induction ms generalizing x with
  | nil => simp [extras] at pos
  | cons m ms ih =>
    obtain ⟨a, t⟩ := p.tail
    by_cases c : cost m = 1
    · have smaller : 0 < extras ms := by
        rw [extras, c] at pos
        omega
      rcases ih t smaller with ⟨ws, q, eq⟩ | ⟨j, ws, s, q, eq⟩
      · exact .inl ⟨m :: ws, q.cons a, by simp [eq]⟩
      let i := lastBox m
      have tag : m = place i := cost_one c a.1
      rw [tag] at a s q ⊢
      by_cases ne : j ≠ i
      · obtain ⟨b, d⟩ := backward a s ne
        rw [commute] at q
        exact .inr ⟨j, place i :: ws, b, q.cons d, by simp [eq]⟩
      · have ji : j = i := by omega
        rw [ji] at s q
        obtain ⟨b, e⟩ := contract a s
        rw [e] at q
        exact .inl ⟨place (i+1) :: ws, q.cons b, by simp [eq]⟩
    · cases m with
      | combine i => exact False.elim (c rfl)
      | split j =>
        cases j with
        | zero => exact False.elim (c rfl)
        | succ j => exact .inr ⟨j, ms, a, t, rfl⟩

theorem shorten (a : r.Small x) (p : r.Complete x ms) (pos : 0 < extras ms) :
    ∃ ws, r.Complete x ws ∧ ws.length+1 = ms.length := by
  rcases shorten_or_front p pos with h | ⟨j, _, e, _⟩
  · exact h
  · have := e.high
    have := a (j+1) (by omega)
    omega

theorem lower_lengths (a : r.Small x) (g : r.Greedy x zs)
    {ms : List Move} (p : r.Complete x ms) (lo : zs.length ≤ n) (hi : n ≤ ms.length) :
    ∃ ws, r.Complete x ws ∧ ws.length = n := by
  by_cases eq : ms.length = n
  · exact ⟨ms, p, eq⟩
  have := excess a g p
  obtain ⟨ws, h, t⟩ := shorten a p (by omega)
  exact lower_lengths a g h lo (by omega)
termination_by ms.length
decreasing_by omega

theorem legal_append (l : r.Legal x ms) (e : r.Enabled (r.run x ms) m) :
    r.Legal x (ms ++ [m]) := by
  induction ms generalizing x with
  | nil => rw [run] at e; simp [Legal, e]
  | cons a zs ih =>
    rw [Legal] at l
    rw [run] at e
    rw [List.cons_append, Legal]
    exact ⟨l.1, ih l.2 e⟩

theorem Best.complete (g : Good x) (p : r.Best x ms) : r.Complete x ms := by
  have legal_good : ∀ (xs : List Move) (y : Board), Good y → r.Legal y xs →
      Good (r.run y xs) := by
    intro xs
    induction xs with
    | nil => intro y h _; exact h
    | cons m xs ih =>
      intro y _ l
      rw [Legal] at l
      exact ih _ l.1.after l.2
  refine ⟨p.1, legal_good _ _ g p.1, fun m e => ?_⟩
  have bad := p.2 _ (legal_append p.1 e)
  simp at bad
  omega

theorem interval (r : Rules) (n : Nat) :
    ∃ short long, r.Greedy (start n) short ∧ r.Best (start n) long ∧
    ∀ t, (∃ ws, r.Complete (start n) ws ∧ ws.length = t) ↔
      short.length ≤ t ∧ t ≤ long.length := by
  obtain ⟨s, p, v, _⟩ := generalized r n
  obtain ⟨l, q⟩ := best_exists r (r.start_budget n)
  refine ⟨s, l, p, q, fun t => ⟨?_, ?_⟩⟩
  · rintro ⟨ws, a, rfl⟩
    exact ⟨v.2 _ a, q.2 _ a.1⟩
  · rintro ⟨lo, hi⟩
    exact lower_lengths (start_small r n) p (q.complete (start_good _)) lo hi

end Ostrowski.Rules
