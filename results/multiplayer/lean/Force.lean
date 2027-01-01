import Rows

namespace Longest.Rules
open Move

/-- Seat numbers are relative to the mover (zero). The previous mover
has index p-1. A seat can force a win if all opposing replies are covered. -/
inductive Force (r : Rules) (p : Int) : Board → Int → Prop where
  | done {a} (none : ∀ m, ¬r.Enabled a m) : Force r p a (p-1)
  | take {a} (m) (legal : r.Enabled a m) (win : Force r p (r.step a m) (p-1)) :
      Force r p a 0
  | wait {a i} (pos : 0 < i) (hi : i < p) (live : ∃ m, r.Enabled a m)
      (all : ∀ m, r.Enabled a m → Force r p (r.step a m) (i-1)) :
      Force r p a i

variable {r : Rules} {p i j : Int} {a d : Board} {m : Move}

theorem Force.index (g : 3 ≤ p) (u : r.Force p a i) : 0 ≤ i ∧ i < p := by
  cases u <;> omega

theorem Force.unique (g : 3 ≤ p) (u : r.Force p a i) (v : r.Force p a j) : i = j := by
  induction u generalizing j with
  | done none =>
    cases v with
    | done => rfl
    | take m e => exact False.elim (none m e)
    | wait _ _ live => obtain ⟨m,e⟩ := live; exact False.elim (none m e)
  | take m e _ ih =>
    cases v with
    | done none => exact False.elim (none m e)
    | take => rfl
    | wait _ _ _ all => have := ih (all m e); omega
  | wait _ _ live _ ih =>
    cases v with
    | done none => obtain ⟨m,e⟩ := live; exact False.elim (none m e)
    | take m e w => have := ih m e w; omega
    | wait _ _ _ all =>
      obtain ⟨m,e⟩ := live
      have := ih m e (all m e)
      omega

theorem Force.after (u : r.Force p a i) (nz : i ≠ 0) (e : r.Enabled a m)
    (eq : r.step a m = d) : r.Force p d (i-1) := by
  subst d
  cases u with
  | done none => exact False.elim (none m e)
  | take => contradiction
  | wait _ _ _ all => exact all m e

theorem Force.play (e : r.Enabled a m) (eq : r.step a m = d) (w : r.Force p d (p-1)) :
    r.Force p a 0 := .take m e (eq.symm ▸ w)

theorem Force.opening (g : 3 ≤ p) (u : r.Force p a 0) :
    ∃ m, r.Enabled a m ∧ r.Force p (r.step a m) (p-1) := by
  generalize eq : (0 : Int) = i at u
  cases u with
  | done => omega
  | take m e w => exact ⟨m,e,w⟩
  | wait => omega

def behind (p i h : Int) := if i < h then i-h+p else i-h

theorem single (g : 3 ≤ p) (lo : 0 ≤ i) (hi : i < p)
    (e : r.Enabled a m) (eq : r.step a m = d)
    (one : ∀ n, r.Enabled a n → n = m) :
    r.Force p a i ↔ r.Force p d (behind p i 1) := by
  by_cases z : i = 0
  · subst i
    rw [show behind p 0 1 = p-1 by unfold behind; split <;> omega]
    refine ⟨?_, Force.play e eq⟩
    intro u
    obtain ⟨n,l,w⟩ := Force.opening g u
    rwa [one n l, eq] at w
  · rw [show behind p i 1 = i-1 by unfold behind; split <;> omega]
    refine ⟨fun u => u.after z e eq, fun w => .wait (by omega) hi ⟨m,e⟩ ?_⟩
    intro n l
    rwa [one n l,eq]

end Longest.Rules
