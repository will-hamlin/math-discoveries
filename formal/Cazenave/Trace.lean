import Cazenave.Induction

/-!
# Deduce the edge inequality from a variational bound

Only two spectral inputs remain: the Rayleigh bound for a positive radius
and the trace budget after charging the negative square energy.
-/

namespace RandicGap
open Finset Real
open scoped Classical
noncomputable section

variable {V : Type*} {G : SimpleGraph V} {S : Finset V} {ρ t : ℝ}

def RayleighUpper (G : SimpleGraph V) (S : Finset V) (ρ : ℝ) : Prop :=
  ∀ f : V → ℝ, form G S f f ≤ ρ * ∑ v ∈ S, (f v)^2

theorem two_rho {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (ρ : ℝ) :
    2 * ρ ≤ x*y + ρ^2 * (1/x * (1/y)) := by
  field_simp
  nlinarith only [sq_nonneg (x*y - ρ)]

theorem edge_bound (hn : 2 ≤ S.card) (hc : Linked G S) (hp : 0 < ρ)
    (hr : RayleighUpper G S ρ) :
    volume G S / 2 ≤ ρ * randic G S := by
  let f := fun v => √(deg G S v)
  have hdeg : ∀ v ∈ S, 0 < deg G S v :=
    fun v hv => lt_of_lt_of_le zero_lt_one (deg_one_le hc hn hv)
  have hf : ∀ v ∈ S, 0 < f v := fun v hv => Real.sqrt_pos.mpr (hdeg v hv)
  have hsum : 2 * ρ * volume G S ≤ form G S f f +
      ρ^2 * form G S (weight G S) (weight G S) := by
    rw [volume, mul_sum, form, form, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun v hv => ?_
    have hm : 2 * ρ * deg G S v = ∑ _ ∈ nbr G S v, 2 * ρ := by
      simp [deg, mul_comm]
    rw [hm, row, row, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun u hu => ?_
    exact two_rho (hf _ hv) (hf _ (nbr_sub G S v hu)) ρ
  have hsq : (∑ v ∈ S, (f v)^2) = volume G S :=
    sum_congr rfl fun v hv => Real.sq_sqrt (hdeg v hv).le
  have hR := hr f
  rw [hsq] at hR
  unfold randic
  apply le_of_mul_le_mul_left _ hp
  linarith only [hsum, hR]

/-- For a connected nonstar of order at least six. The trace inequality
is the only nonvariational spectral input. -/
theorem squared_of_energy (hn : 6 ≤ S.card) (hc : Linked G S) (hnon : Nonstar G S)
    (hp : 0 < ρ) (hr : RayleighUpper G S ρ)
    (htrace : ρ^2 + (max t 0)^2 + ((S.card : ℝ) - 1) ≤ volume G S) :
    (S.card : ℝ) - 1 + t < (randic G S)^2 :=
  squared_of_trace hn hc hnon (edge_bound (by omega) hc hp hr) htrace

#print axioms edge_bound
#print axioms squared_of_energy

end
end RandicGap
