import Cutoff
namespace Longest.Rules

theorem start_row (n : Nat) : start n = row n 0 0 0 := by
  funext i
  unfold start row dot
  grind

theorem sharp (r : Rules) (k : Nat) :
    (∀ n : Nat, k ≤ n → (r.W (start n) ↔ r.base%2=1)) ↔ r.threshold ≤ (k : Int) := by
  refine ⟨?_,?_⟩
  · intro all
    apply Int.le_of_not_gt
    intro h
    have pos := threshold_pos r
    let n := (r.threshold-1).toNat
    have e : (n : Int) = r.threshold-1 := by unfold n;omega
    have low : r.threshold-1 < r.fourth := by
      have := r.rates
      unfold threshold
      split <;> omega
    have a := all n (by omega)
    rw [all_inputs, e, if_pos low] at a
    have := last_failure r
    omega
  · intro h n nk
    rw [start_row]
    exact always (by omega)

theorem both_seats (r : Rules) (n : Nat) (d : Bool) :
    r.Seat (start n) d ↔
      d = decide ((if (n : Int) < r.fourth then r.shortPrice n else r.base)%2=1) := by
  obtain ⟨p,h⟩ := determined r (start_budget n)
  have eq : p = decide ((if (n : Int) < r.fourth then r.shortPrice n else r.base)%2=1) := by
    cases p with
    | true => exact (decide_eq_true ((all_inputs r n).mp h)).symm
    | false =>
      apply Eq.symm
      apply decide_eq_false
      intro q
      have := h.unique ((all_inputs r n).mpr q)
      contradiction
  exact ⟨fun v => (v.unique h).trans eq,fun e => by rw [e,← eq];exact h⟩

end Longest.Rules
