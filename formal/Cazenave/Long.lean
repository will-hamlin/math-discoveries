import Cazenave.Charges
import Cazenave.Diameter

/-! The quantitative estimate for a long geodesic and the logarithmic corollary. -/
namespace DiameterGap
open Real Finset RandicGap
open scoped Classical
noncomputable section

variable {V : Type*} {G : SimpleGraph V} {S P : Finset V} {l : V → ℤ} {a b : V} {d : ℝ}

/-- Any positive upper bound d on the degrees suffices for the quantitative estimate. -/
theorem Spine.long (path : Spine G S P l a b)
    (hmin : ∀ u ∈ S, 1 ≤ deg G S u) (hmax : ∀ u ∈ S, deg G S u ≤ d)
    (hd : 0 < d) :
    ((P.card:ℝ)-1) + 2*√2-2 + 3*(S \ P).card/(5*√d) ≤ 2 * randic G S := by
  let X := S \ P
  let T := ∑ v ∈ X, 1/cap X l d v
  have ht : 0 ≤ T :=
    sum_nonneg fun v _ ↦ div_nonneg (by norm_num) (cap_pos X l hd v).le
  have hu := total_nonneg X l
  have hb : (X.card:ℝ) ≤ T * √d := by
    unfold T
    rw [sum_mul]
    calc
      _ = ∑ _ ∈ X, (1:ℝ) := by simp
      _ ≤ _ := by
        refine sum_le_sum fun v _ ↦ ?_
        rw [div_mul_eq_mul_div,one_mul,one_le_div (cap_pos X l hd v)]
        exact min_le_left _ _
  have hcap : ∀ v ∈ X, cap X l d v ≤ radius X l (l v) :=
    fun _ _ ↦ min_le_right _ _
  have ho : (total X l)^2 ≤ T*(4+√3)*total X l := by
    rw [sq, mul_comm T]
    exact mul_le_mul_of_nonneg_right (reserve_sum X l _
      (fun v _ ↦ cap_pos X l hd v) hcap) hu
  have hv : 3*(X.card:ℝ)/(5*√d) ≤ 3/5*T := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hcost := path.cost hmax hd hmin
  change T - 5/72*total X l ≤ _ at hcost
  change _ + 3*(X.card:ℝ)/(5*√d) ≤ _
  linarith only [hv,hcost,layer_sum ht hu ho]

theorem Spine.long_log (path : Spine G S P l a b)
    (hmin : ∀ u ∈ S, 1 ≤ deg G S u) (hmax : ∀ u ∈ S, deg G S u ≤ d)
    (hd : 2 ≤ d) (attained : ∃ u ∈ S, deg G S u = d) :
    (P.card:ℝ)-1 + log d < 2 * randic G S := by
  have hd0 : 0 < d := by linarith
  obtain ⟨v,hv,he⟩ := attained
  have hsize : d ≤ 2 + ((S \ P).card:ℝ) := he ▸ path.degree_off hv
  have hext : 3*(d-2)/(5*√d) ≤ 3*(S \ P).card/(5*√d) :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  linarith only [path.long hmin hmax hd0, hext, log_step hd]

#print axioms Spine.long
#print axioms Spine.long_log
end
end DiameterGap
