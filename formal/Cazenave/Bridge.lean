import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The bridge calculation on an explicit two-dimensional test space

BridgeGraph, TestPlane and BridgeAnswer supply the index bound, radius,
quadratic forms and the variational argument for the graph.
-/

namespace BridgeRadius
open Real
noncomputable section

def normSq (k x y : ℝ) :=
  (27^2 + 28^2 + (k-2)*29^2)*(x^2 + y^2)

def energy (k x y : ℝ) :=
  ((k-2)*(k-3)*29^2 + 2*(k-2)*29*(27+28))*(x^2+y^2) + 2*27^2*x*y

theorem plane (k x y : ℝ) (hk : 29 ≤ k) (hxy : 0 < x^2 + y^2) :
    (k - log 3) * normSq k x y < energy k x y := by
  have hgap : (k - log 3) * (841*k-169) <
      ((k-2)*(k-3)*29^2 + 2*(k-2)*29*(27+28)) - 729 := by
    have h0 : 0 < 841*k-169 := by linarith
    have h1 : 5491 / 5000 < log 3 := by linarith [Real.log_three_gt_d9]
    linarith only [mul_lt_mul_of_pos_right h1 h0, hk]
  have h2 := mul_lt_mul_of_pos_right hgap hxy
  unfold energy normSq
  linarith only [h2, sq_nonneg (x+y)]

theorem strict_of_variation {k R t : ℝ} (hk : 29 ≤ k) (hR : R ≤ k)
    (hmm : ∃ x y : ℝ, 0 < x^2+y^2 ∧ energy k x y ≤ t * normSq k x y) :
    R - log 3 < t := by
  obtain ⟨x, y, hxy, he⟩ := hmm
  have hn : 0 < normSq k x y := by
    apply mul_pos _ hxy
    linarith
  have ht := lt_of_mul_lt_mul_right (lt_of_lt_of_le (plane k x y hk hxy) he) hn.le
  linarith

#print axioms plane
#print axioms strict_of_variation

end
end BridgeRadius
