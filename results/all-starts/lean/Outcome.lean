import Solution

namespace NoSplit

/-- True means a win for the side to move under normal play. -/
inductive Outcome : Bool → Board → Prop where
  | won {x y : Board} (move : MoveTo x y) (after : Outcome false y) : Outcome true x
  | lost {x : Board} (all : ∀ y, MoveTo x y → Outcome true y) : Outcome false x

theorem Outcome.unique {d e : Bool} {x : Board} (p : Outcome d x) (q : Outcome e x) :
    d = e := by
  induction p generalizing e with
  | won m _ ih =>
    cases q with
    | won => rfl
    | lost all => have := ih (all _ m); contradiction
  | lost _ ih =>
    cases q with
    | won m b => have := ih _ m b; contradiction
    | lost => rfl

theorem Tree.wins {x : Board} {d : Bool} {t : Int} (p : Tree d x t)
    (par : t%2 = extra d) : Outcome d x := by
  induction p with
  | @done d x e =>
    cases d with
    | true => simp [extra] at par
    | false =>
      apply Outcome.lost
      intro y m
      cases m with
      | join i a => exact False.elim (e.1 i a)
      | split i h => exact False.elim (e.2 i h)
  | choose m _ ih =>
    exact .won m (ih (by simp [extra] at par ⊢; omega))
  | cover _ _ ih =>
    exact .lost (fun y m => ih y m (by simp [extra] at par ⊢; omega))

theorem classification {N P u : Int} {y : Board} (pos : 0 ≤ N)
    (a : Target N P y) (s : Bonus y u) (d : Bool) :
    Outcome d (start N) ↔ d = decide ((P+u)%2=1) := by
  have w := winner_all N pos a s
  have p := w.wins (by unfold extra; split <;> simp_all only [decide_eq_true_eq] <;> omega)
  exact ⟨fun q => q.unique p, fun eq => eq.symm ▸ p⟩

def exampleBoard (i : Nat) : Int := if i = 1 ∨ i = 5 then 1 else 0

theorem example_eval (f : Board) (k : Nat) (h : 6 ≤ k) :
    dot f exampleBoard k = dot f exampleBoard 6 := by
  induction h with
  | refl => rfl
  | @step j hj ih =>
    change 6 ≤ j at hj
    rw [dot, ih, show exampleBoard j = 0 by unfold exampleBoard; rw [if_neg (by omega)]]
    simp

theorem example_target : Target 74 48 exampleBoard ∧ Bonus exampleBoard 1 := by
  have t : ∀ i, exampleBoard i ≤ 1 := by intro i; unfold exampleBoard; split <;> omega
  have b : Low exampleBoard 5 := by
    refine ⟨by decide,by decide,by decide,?_⟩
    intro i l h
    unfold exampleBoard
    rw [if_neg (by omega)]
  refine ⟨⟨?_,by decide,⟨?_,?_⟩,⟨6,?_⟩,⟨6,?_⟩⟩,by decide,by decide,?_⟩
  · intro i; unfold exampleBoard; split <;> omega
  · intro i a
    have l := a.1
    by_cases e : i=1
    · subst i; have h : 2 ≤ exampleBoard 1 := a.2; have := t 1; omega
    · have := (a.high (by omega)).1
      have := t i
      omega
  · exact no_high (fun i h => by have := t i; omega) (by decide)
  · intro i h; rw [example_eval _ i h]; decide
  · intro i h; rw [example_eval _ i h]; decide
  · exact ⟨fun _ => ⟨5,b,by decide⟩, fun _ => rfl⟩

theorem seventy_four : Outcome true (start 74) ∧ Tree true (start 74) 49 :=
  ⟨(classification (by decide) example_target.1 example_target.2 true).2 (by decide),
    winner_all 74 (by decide) example_target.1 example_target.2⟩

end NoSplit
