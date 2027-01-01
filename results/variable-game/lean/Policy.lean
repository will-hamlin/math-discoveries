import Combines
import Termination

namespace Ostrowski.Rules
open Move
variable {r : Rules} {x y : Board} {i j b : Nat} {m : Move} {ms zs : List Move}

def Choice (r : Rules) (x : Board) : Move → Prop
  | split j => r.Enabled x (split j)
  | combine i => r.Calm x ∧ r.First x i

/-- Every available split is a permitted choice. Once none is left,
    take the first available combine. Continue until stuck. -/
inductive Policy (r : Rules) : Board → List Move → Prop where
  | stop {x : Board} (endgame : ∀ m, ¬r.Enabled x m) : Policy r x []
  | go {x : Board} {m : Move} {ms : List Move} (head : r.Choice x m) (rest : Policy r (r.step x m) ms) :
      Policy r x (m :: ms)

theorem Choice.enabled (h : r.Choice x m) : r.Enabled x m := by
  cases m with
  | split => exact h
  | combine => rw [Choice] at h; exact h.2.1

theorem Choice.front (c : r.Choice x m) (h : r.Best x ms) : r.Front x ms m := by
  cases m with
  | split => exact split_front h c
  | combine =>
    rw [Choice] at c
    exact least_front c.1 c.2 h

theorem Policy.optimal (p : r.Policy x ms) (h : r.Best x zs) :
    r.Best x ms ∧ zs.Perm ms := by
  induction p generalizing zs with
  | stop no =>
    cases zs with
    | nil => exact ⟨h, .refl _⟩
    | cons m _ => exact False.elim (no m h.head)
  | go c _ ih =>
    obtain ⟨ws, perm, a⟩ := c.front h
    obtain ⟨v, t⟩ := ih a.tail
    have u := perm.trans (t.cons _)
    exact ⟨h.reorder u (by rw [Legal]; exact ⟨c.enabled, v.1⟩), u⟩

theorem some_first {i : Nat} (e : r.Enabled x (combine i)) : ∃ t, r.First x t := by
  by_cases first : ∀ j, r.Enabled x (combine j) → i ≤ j
  · exact ⟨i, e, first⟩
  · obtain ⟨j, z⟩ := Classical.not_forall.mp first
    have cj : r.Enabled x (combine j) := Classical.byContradiction fun no =>
      z (fun b => False.elim (no b))
    have : j < i := Nat.lt_of_not_ge (fun lt => z (fun _ => lt))
    exact some_first cj
termination_by i

theorem choose (e : r.Enabled x m) : ∃ n, r.Choice x n := by
  by_cases calm : r.Calm x
  · cases m with
    | split i =>
      have := e.high
      have := calm i
      omega
    | combine i =>
      obtain ⟨j, cj⟩ := some_first e
      exact ⟨combine j, by rw [Choice]; exact ⟨calm, cj⟩⟩
  · obtain ⟨u, hu⟩ := Classical.not_forall.mp calm
    exact ⟨split u, can_split e.good (by omega)⟩

theorem policy_exists (r : Rules) (f : r.Budget x b) : ∃ ms, r.Policy x ms := by
  induction b generalizing x with
  | zero =>
    exact ⟨[], .stop (fun _ en => Nat.lt_irrefl 0 (f.drop en).1)⟩
  | succ b ih =>
    by_cases h : ∃ m, r.Enabled x m
    · obtain ⟨m, e⟩ := h
      obtain ⟨n, c⟩ := choose e
      obtain ⟨ms, p⟩ := ih (f.drop c.enabled).2
      exact ⟨n :: ms, .go c p⟩
    · exact ⟨[], .stop (fun m en => h ⟨m, en⟩)⟩

/-- Longest games on a common board have the same multiset of all moves. -/
theorem uniqueness (f : r.Budget x b) (a : r.Best x ms) (d : r.Best x zs) : ms.Perm zs := by
  obtain ⟨ws, p⟩ := policy_exists r f
  exact (p.optimal a).2.trans (p.optimal d).2.symm

theorem all_counts (r : Rules) (n : Nat) (a : r.Best (start n) ms)
    (d : r.Best (start n) zs) (m : Move) : ms.count m = zs.count m :=
  (uniqueness (r.start_budget n) a d).count_eq m

/-- A complete first phase, with the end board made explicit. -/
inductive Lazy (r : Rules) : Board → List Move → Board → Prop where
  | done {x : Board} (q : r.Calm x) : Lazy r x [] x
  | next {x y : Board} {j : Nat} {ms : List Move} (e : r.Enabled x (split j)) (tail : Lazy r (r.step x (split j)) ms y) :
      Lazy r x (split j :: ms) y

theorem Lazy.calm (l : r.Lazy x ms y) : r.Calm y := by
  induction l with
  | done q => exact q
  | next _ _ ih => exact ih

theorem Lazy.budget (l : r.Lazy x ms y) (f : r.Budget x b) : ∃ t, r.Budget y t := by
  induction l generalizing b with
  | done => exact ⟨b, f⟩
  | next e _ ih => exact ih (f.drop e).2

theorem lazy_exists (r : Rules) (f : r.Budget x b) (g : Good x) :
    ∃ ms y, r.Lazy x ms y := by
  induction b generalizing x with
  | zero =>
    refine ⟨[], x, .done (fun u => ?_)⟩
    apply Classical.byContradiction
    intro no
    exact Nat.lt_irrefl 0 (f.drop (can_split (r := r) (j := u) g (by omega))).1
  | succ b ih =>
    by_cases calm : r.Calm x
    · exact ⟨[], x, .done calm⟩
    obtain ⟨j, no⟩ := Classical.not_forall.mp calm
    have e : r.Enabled x (split j) := can_split g (by omega)
    obtain ⟨ws, y, l⟩ := ih (f.drop e).2 e.after
    exact ⟨split j :: ws, y, .next e l⟩

theorem Lazy.then_policy (l : r.Lazy x ms y) (p : r.Policy y zs) :
    r.Policy x (ms ++ zs) := by
  induction l with
  | done => exact p
  | next e _ ih => exact .go e (ih p)

/-- Every prescribed complete split phase and every policy continuation from
    its end board give a permutation of every longest play. -/
theorem factor (f : r.Budget x b) (l : r.Lazy x ms y) (h : r.Best x zs) :
    ∃ ts, r.Policy y ts ∧ r.Best x (ms ++ ts) ∧ zs.Perm (ms ++ ts) := by
  obtain ⟨_, budget⟩ := l.budget f
  obtain ⟨ts, p⟩ := policy_exists r budget
  exact ⟨ts, p, (l.then_policy p).optimal h⟩

theorem Lazy.front (l : r.Lazy x ms y) (a : r.Enabled x (split i)) :
    ∃ ws, ms.Perm (split i :: ws) ∧ r.Lazy (r.step x (split i)) ws y := by
  induction l with
  | done q =>
    have := q i
    have := a.high
    omega
  | @next x y j ms e l ih =>
    by_cases eq : j = i
    · subst j
      exact ⟨ms, .refl _, l⟩
    have dis : ∀ u, r.need (split j) u = 0 ∨ r.need (split i) u = 0 := by
      intro u
      simp only [need]
      grind
    obtain ⟨ws, p, tail⟩ := ih (disjoint_step e a dis)
    rw [commute] at tail
    exact ⟨split j :: ws, (p.cons _).trans (List.Perm.swap _ _ ws),
      .next (disjoint_step a e (fun u => (dis u).symm)) tail⟩

theorem lazy_unique {z : Board} (l : r.Lazy x ms y) (p : r.Lazy x zs z) :
    y = z ∧ ms.Perm zs := by
  induction l generalizing zs z with
  | done q =>
    cases p with
    | done => exact ⟨rfl, .refl _⟩
    | @next _ _ j _ e _ =>
      have := q j
      have := e.high
      omega
  | next e _ ih =>
    obtain ⟨ws, perm, tail⟩ := p.front e
    obtain ⟨eq, t⟩ := ih tail
    exact ⟨eq, (t.cons _).trans perm.symm⟩

/-- Starting from n units, one can select a single first-phase board.
    Every longest play can be reordered to use any complete split phase
    followed by the policy on that board. -/
theorem two_phases (r : Rules) (n : Nat) :
    (∃ ws, r.Best (start n) ws) ∧
    ∃ ms y, r.Lazy (start n) ms y ∧
      (∀ ls z, r.Lazy (start n) ls z → y = z ∧ ms.Perm ls) ∧
      ∀ zs, r.Best (start n) zs →
        ∃ ts, r.Policy y ts ∧ r.Best (start n) (ms ++ ts) ∧ zs.Perm (ms ++ ts) := by
  have f := r.start_budget n
  obtain ⟨ms, y, l⟩ := lazy_exists r f (start_good n)
  exact ⟨best_exists r f, ms, y, l, fun _ _ => lazy_unique l, fun _ => factor f l⟩

end Ostrowski.Rules
