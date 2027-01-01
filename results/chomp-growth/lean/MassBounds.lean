import Excess
import Pressure
import Delay
import Lag

/-! Two quantified lower bounds on the total excess. The constants
are rational. In particular the comparisons do not use numerical fits. -/

namespace Chomp.Scale
open Finset
open scoped Classical
noncomputable section

variable {k : ℕ} {c b : ℚ}

def alpha : ℚ := 191 / 500

theorem trade (hk : 0 < k) (sl : Slope c b) (N : ℕ) :
    (19/100 + (C^2-1)) * (X k N / b - L k N - 7 - 14 * E c k N) ≤
      (C^2-1) * X k N + (21/200) * L k N + 8 * E c k N := by
  have low := lag_lower hk N
  have up := lag_upper hk sl N
  have need := pressure hk sl N
  have split := short_total k N
  have bound := long_bound hk N
  unfold C at up ⊢
  linarith only [low,up,need,split,bound]

theorem diagonal_mass (hk : 0 < k) (N : ℕ) :
    L k N / 165000 - 1/2 ≤ E C k N := by
  have sl : Slope C beta := by norm_num [Slope,C,beta]
  have t := trade hk sl N
  have x := x_floor hk C N
  have nn : 0 ≤ L k N := sum_nonneg (fun i _ => (mpos hk i).le)
  unfold C beta at *
  linarith only [t,x,nn]

theorem start_mass (hk : 0 < k) (N : ℕ) :
    L k N / 25000 - 2 ≤ Z alpha k N := by
  have sl : Slope (2-alpha) (309/809) := by norm_num [Slope,C,alpha]
  have t := trade hk sl N
  have x := x_ceiling hk (show 2-alpha ≤ 2 by norm_num [alpha]) N
  rw [show 2 - (2-alpha) = alpha by ring] at x
  have y := density_mass hk (show 0 ≤ alpha by norm_num [alpha]) N
  have nn : 0 ≤ L k N := sum_nonneg (fun i _ => (mpos hk i).le)
  unfold C alpha at *
  linarith only [t,x,y,nn]

end
end Chomp.Scale
