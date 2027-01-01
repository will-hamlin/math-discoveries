import Table41
import Envelope

/-! The sharp cutoff in the proposed diagonal inequality. -/

namespace Chomp.Gate

def offsets : List Nat := [
   1, 0, 2, 0, 0, 4, 0, 5, 0, 6,
   0, 7, 0, 0, 9, 0, 0,11, 0,12,
   0, 0,14, 0,15, 0,16, 0,17,18,
  19,20,21,22,24,25,26,27,28,29,30]

def b (r : Nat) := offsets[r]?.getD 0

set_option maxRecDepth 32768
set_option maxHeartbeats 1500000

theorem cert : policy grid41 b 41 10 = true := by decide +kernel

theorem small : prefixCheck grid41 41 10 37 = true := by decide +kernel

theorem offset_tail : ∀ r < 41, 25 ≤ r → b r + 10 ≤ r := by
  have ok : allLt (fun r => decide (25 ≤ r → b r + 10 ≤ r)) 41 = true := by decide +kernel
  exact fun r hr => of_decide_eq_true ((allLt_iff _ _).mp ok _ hr)

variable {p q r : Nat}

theorem ten (hr : 37 ≤ r) (rq : r ≤ q) : f q r + 10 ≤ q+r :=
  extend certified41 cert small (fun i hi l => offset_tail i hi (by omega)) hr rq

theorem diagonal (q : Nat) (hq : 37 ≤ q) : D q + 10 ≤ 2*q := by
  have := ten hq (Nat.le_refl q)
  unfold D
  omega

theorem cutoff : D 36 = 63 ∧ D 37 = 64 := by
  unfold D
  rw [table_sound certified41 (by decide : 36 < 41) (Nat.le_refl 36),
      table_sound certified41 (by decide : 37 < 41) (Nat.le_refl 37)]
  decide +kernel

theorem wide (hr : 25 ≤ r) (rq : r ≤ q) (hq : 38 ≤ q ∨ 64 ≤ f q r) :
    f q r + 10 ≤ q+r := by
  by_cases early : q < 41
  · have ok : allLt (fun i => allLt (fun j =>
        decide (25 ≤ j → (38 ≤ i ∨ 64 ≤ grid41 i j) → grid41 i j + 10 ≤ i+j))
        (i+1)) 41 = true := by decide +kernel
    have v := (allLt_iff _ _).mp ((allLt_iff _ _).mp ok q early) r (by omega)
    rw [table_sound certified41 early rq] at hq ⊢
    exact of_decide_eq_true v hr hq
  have a := envelope certified41 cert (show 41 ≤ q by omega) rq
  unfold budget at a
  split at a
  next e => have := offset_tail r e hr; omega
  next => omega

theorem top_bound (h : Losing p q r) (rp : 25 ≤ r) (rq : r ≤ q)
    (qp : q ≤ p) (t : 38 ≤ q ∨ 64 ≤ p) : p + 10 ≤ q+r := by
  have e := (losing_iff (by omega) qp rq).mp h
  rw [← e] at t ⊢
  exact wide rp rq t

theorem border_examples :
    Losing 63 36 36 ∧ Losing 63 37 35 ∧ Losing 64 37 37 := by
  refine ⟨board (Nat.le_refl 36) (by decide) cutoff.1,
    board (by decide) (by decide) ?_,board (Nat.le_refl 37) (by decide) cutoff.2⟩
  rw [table_sound certified41 (by decide) (by decide)]
  decide +kernel

end Chomp.Gate
