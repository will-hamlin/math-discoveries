import Majority
import Case112
import Case113
import Case114
import Case115
import Case123
import Case124
import Case125
import Case134
import Case135
import Case145
import Case212
import Case213
import Case214
import Case215
import Case223
import Case224
import Case225
import Case234
import Case235
import Case245
import Case312
import Case313
import Case314
import Case315
import Case323
import Case324
import Case325
import Case334
import Case335
import Case345

namespace Five
open Longest Longest.Rules

/-- Least uniform cutoff for two seats against three, 1 ≤ k ≤ 3. -/
def bound (k : Nat) := if k = 1 then 11 else if k = 2 then 28 else 62

theorem two_lose (k n : Nat) (i j : Int)
    (hk : 1 ≤ k) (hu : k ≤ 3) (hn : bound k ≤ n)
    (hi : 0 ≤ i) (hij : i < j) (hj : j < 5) :
    ¬(game k).Team (owns i j) (start n) 0 := by
  have e : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  have f : (i = 0 ∧ j = 1) ∨
      (i = 0 ∧ j = 2) ∨
      (i = 0 ∧ j = 3) ∨
      (i = 0 ∧ j = 4) ∨
      (i = 1 ∧ j = 2) ∨
      (i = 1 ∧ j = 3) ∨
      (i = 1 ∧ j = 4) ∨
      (i = 2 ∧ j = 3) ∨
      (i = 2 ∧ j = 4) ∨
      (i = 3 ∧ j = 4) := by omega
  rcases e with rfl | rfl | rfl
  all_goals
    rcases f with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exact Case112 n hn
  exact Case113 n hn
  exact Case114 n hn
  exact Case115 n hn
  exact Case123 n hn
  exact Case124 n hn
  exact Case125 n hn
  exact Case134 n hn
  exact Case135 n (by change 11 ≤ n at hn; omega)
  exact Case145 n hn
  exact Case212 n hn
  exact Case213 n hn
  exact Case214 n hn
  exact Case215 n hn
  exact Case223 n hn
  exact Case224 n hn
  exact Case225 n hn
  exact Case234 n hn
  exact Case235 n hn
  exact Case245 n hn
  exact Case312 n hn
  exact Case313 n hn
  exact Case314 n hn
  exact Case315 n hn
  exact Case323 n hn
  exact Case324 n hn
  exact Case325 n hn
  exact Case334 n hn
  exact Case335 n hn
  exact Case345 n hn

theorem three_win (k n : Nat) (i j : Int)
    (hk : 1 ≤ k) (hu : k ≤ 3) (hn : bound k ≤ n)
    (hi : 0 ≤ i) (hij : i < j) (hj : j < 5) :
    (game k).Team (fun s => ¬owns i j s) (start n) 0 :=
  complement_team (start_budget n) (two_lose k n i j hk hu hn hi hij hj)

/-- The two allies in seats 3 and 4 win immediately below each cutoff. -/
theorem last_exception (k : Nat) (hk : 1 ≤ k) (hu : k ≤ 3) :
    (game k).Team (owns 2 3) (start (bound k - 1)) 0 := by
  have e : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases e with rfl | rfl | rfl
  · exact Lower1
  · exact Lower2
  · exact Lower3

/-- Uniform over all distinct pairs of seats, ordered by increasing label. -/
theorem sharp (k N : Nat) (hk : 1 ≤ k) (hu : k ≤ 3) :
    (∀ (n : Nat) (i j : Int), 2 ≤ n → N ≤ n → 0 ≤ i → i < j → j < 5 →
      (game k).Team (fun s => ¬owns i j s) (start n) 0) ↔ bound k ≤ N := by
  constructor
  · intro wins
    have lo : 3 ≤ bound k := by
      unfold bound
      repeat' split
      all_goals omega
    apply Classical.byContradiction
    intro h
    exact exclusive (last_exception k hk hu)
      (wins (bound k - 1) 2 3 (by omega) (by omega) (by decide) (by decide) (by decide))
  · intro h n i j _ hn hi hij hj
    exact three_win k n i j hk hu (by omega) hi hij hj

/-- Seat labels 2 and 4 in the formalization are players 3 and 5. -/
theorem never35 (n : Nat) (hn : 2 ≤ n) :
    ¬(game 1).Team (owns 2 4) (start n) 0 := Case135 n hn

#print axioms sharp
#print axioms never35
#print axioms last_exception
#print axioms two_lose
#print axioms three_win
end Five
