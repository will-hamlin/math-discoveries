import Output

/-! Add a separate pile of three counters. Now the periodic set is exactly
the set of positions where the player to move loses. -/
namespace TwoChains
open Nat.Partrec (Code)
noncomputable section

def loses (R : Cross) (a m n : ℕ) : Prop :=
  (∀ i, i < a → ¬ loses R i m n) ∧
  (∀ u v, Move R m n u v → ¬ loses R a u v)
termination_by a+m+n
decreasing_by
  · omega
  · rename_i h
    unfold Move at h
    omega

theorem loses_iff (R : Cross) (a m n : ℕ) :
    loses R a m n ↔ grundy R m n = a := by
  rw [loses]
  constructor
  · rintro ⟨left,right⟩
    rcases lt_trichotomy (grundy R m n) a with l | eq | g
    · exact False.elim (left _ l ((loses_iff R _ m n).mpr rfl))
    · exact eq
    · obtain ⟨u,v,h,k⟩ := smaller g
      exact False.elim (right u v h ((loses_iff R a u v).mpr k))
  · intro eq
    constructor
    · intro i l h
      have e := (loses_iff R i m n).mp h
      omega
    · intro u v h j
      have e := (loses_iff R a u v).mp j
      exact no_same (R := R) (m := m) (n := n) ⟨u,v,h,e.trans eq.symm⟩
termination_by a+m+n
decreasing_by all_goals first | omega | (unfold Move at *; omega)

def LosingPeriod (R : Cross) (b p : ℕ) :=
  0 < p ∧ ∀ m ≥ b, ∀ n, loses R 3 m n ↔ loses R 3 (m+p) (n+p)

theorem period_iff (R : Cross) (b p : ℕ) :
    LosingPeriod R b p ↔ Period3 R b p := by
  simp only [LosingPeriod,Period3,loses_iff]

theorem losing_point (e : Code) (m n : ℕ) :
    loses (instanceFor e) 3 m n ↔ n = point (e,m) :=
  (loses_iff _ _ _ _).trans (point_spec e m n)

theorem losing_periods (e : Code) (p : ℕ) :
    (∃ b, LosingPeriod (instanceFor e) b p) ↔ 0 < p ∧ p % 4 = 0 := by
  simp only [period_iff]
  exact (four_promise e).2.2 p

theorem no_losing_bound : ¬ ∃ B : Code → ℕ, Computable B ∧
    ∀ e, ∃ p, LosingPeriod (instanceFor e) (B e) p := by
  simp only [period_iff]
  exact no_bound_four

theorem no_losing_certificate :
    ¬REPred (fun e : Code => LosingPeriod (instanceFor e) 0 4) :=
  fun a => no_certificate (a.of_eq (fun e => period_iff (instanceFor e) 0 4))

end
end TwoChains
