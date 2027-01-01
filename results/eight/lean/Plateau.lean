import Queue

/-! A single bounded potential controls all the tests in a window. -/

namespace Mex

theorem phase_add {p t u : ℕ} (h : t % p = u % p) (k : ℕ) :
    (t+k) % p = (u+k) % p := by
  rw [Nat.add_mod t k,Nat.add_mod u k,h]

theorem phase_mul (p t i : ℕ) : (t+i*p) % p = t % p := by
  simp

theorem shift_by {p t u : ℕ} (le : t ≤ u) (phase : t % p = u % p) :
    ∃ i, u = t+i*p := by
  have lt : t / p ≤ u / p := Nat.div_le_div_right le
  refine ⟨u/p-t/p, ?_⟩
  have b := Nat.mod_add_div t p
  have c := Nat.mod_add_div u p
  rw [Nat.mul_comm,Nat.mul_sub]
  omega

theorem find_flat (v : ℕ → ℕ) (k d : ℕ) (mono : Monotone v)
    (bound : ∀ t, v t ≤ k) : ∃ S ≤ k*d, v S = v (S+d) := by
  by_contra h
  have step : ∀ j ≤ k+1, j ≤ v (j*d) := by
    intro j
    induction j with
    | zero => exact fun _ => Nat.zero_le _
    | succ j ih =>
      intro le
      have b : j*d ≤ k*d := Nat.mul_le_mul_right _ (by omega)
      have n : v (j*d) ≠ v (j*d+d) := fun e => h ⟨_,b,e⟩
      have w := mono (show j*d ≤ j*d+d by omega)
      have y := ih (by omega)
      rw [Nat.succ_mul]
      omega
  have := step (k+1) le_rfl
  have := bound ((k+1)*d)
  omega

namespace Stream
open Finset
open scoped Classical
noncomputable section
variable {m p t u S : ℕ} (a : Stream m p)

def score (w t : ℕ) := ∑ i ∈ range w, a.shared t (t+i*p)

theorem score_le (w t : ℕ) : a.score w t ≤ w*m := by
  calc
    _ ≤ ∑ _i ∈ range w, m := sum_le_sum (fun _ _ => a.shared_le _ _)
    _ = _ := by simp

theorem lag_step (i t : ℕ) : a.shared t (t+i*p) ≤ a.shared (t+1) (t+1+i*p) := by
  rw [show t+1+i*p=t+i*p+1 by omega]
  exact a.grow (phase_mul _ _ _).symm

theorem score_mono (w : ℕ) : Monotone (a.score w) := by
  apply monotone_nat_of_le_succ
  exact fun t => sum_le_sum (fun i _ => a.lag_step i t)

theorem lag_flat {w i : ℕ} (h : a.score w t = a.score w (t+1)) (hi : i < w) :
    a.shared t (t+i*p) = a.shared (t+1) (t+i*p+1) := by
  rw [show t+i*p+1=t+1+i*p by omega]
  apply le_antisymm (a.lag_step _ _)
  by_contra b
  have l : a.score w t < a.score w (t+1) :=
    sum_lt_sum (fun j _ => a.lag_step j t) ⟨i,mem_range.mpr hi,lt_of_not_ge b⟩
  exact (ne_of_lt l) h

theorem interval_flat {w : ℕ} (h : a.score w S = a.score w (S+w*p))
    (st : S ≤ t) (tu : t ≤ u) (ue : u < S+w*p) (phase : t % p = u % p) :
    a.shared t u = a.shared (t+1) (u+1) := by
  obtain ⟨i,rfl⟩ := shift_by tu phase
  have hi : i < w := by
    by_contra b
    have := Nat.mul_le_mul_right p (show w ≤ i by omega)
    omega
  apply a.lag_flat _ hi
  have a₁ := a.score_mono w st
  have a₂ := a.score_mono w (show t ≤ t+1 by omega)
  have a₃ := a.score_mono w (show t+1 ≤ S+w*p by omega)
  omega

theorem plateau (w : ℕ) :
    ∃ S ≤ w*m*(w*p), a.good (fun t => S ≤ t ∧ t < S+w*p) := by
  obtain ⟨S,b,h⟩ := find_flat _ _ (w*p) (a.score_mono w) (a.score_le w)
  refine ⟨S,b,?_⟩
  intro t ht u hu phase
  apply a.clean_of_eq phase
  rcases le_total t u with tu | ut
  · exact a.interval_flat h ht.1 tu hu.2 phase
  rw [a.shared_symm t u, a.shared_symm (t+1)]
  exact a.interval_flat h hu.1 ut ht.2 phase.symm

end
end Stream
end Mex
