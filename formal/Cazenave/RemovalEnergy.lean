import Cazenave.Graph

/-!
For any induced graph, write V for the sum of the degrees, q for the
number of nonisolated vertices and M = V - q + 1.  The Rayleigh quotient
is bounded above by √M.  If there is an edge, an oriented sum with every
degree increased by one is at least √M.
-/
namespace RandicGap.Removal
open Finset Real
open scoped Classical
noncomputable section

variable {V : Type*} (G : SimpleGraph V) (S : Finset V)

def active := S.filter (fun v ↦ 0 < deg G S v)
def budget : ℝ := volume G S - (active G S).card + 1
def shifted (v : V) : ℝ := 1/√(deg G S v+1)
def total := form G S (shifted G S) (shifted G S)

variable {G S} {v u : V}

theorem mem_active : v ∈ active G S ↔ v ∈ S ∧ 0 < deg G S v := mem_filter

theorem count_one (hv : v ∈ active G S) : 1 ≤ deg G S v := by
  have hp := (mem_active.mp hv).2
  unfold deg at *
  exact_mod_cast (show 1 ≤ (nbr G S v).card from Nat.succ_le_of_lt
    (by exact_mod_cast hp : 0 < (nbr G S v).card))

theorem incident (hu : u ∈ nbr G S v) (hv : v ∈ S) : v ∈ active G S := by
  apply mem_active.mpr
  exact ⟨hv, by unfold deg; exact_mod_cast card_pos.mpr ⟨u,hu⟩⟩

theorem neighbors (hv : v ∈ S) : nbr G S v ⊆ (active G S).erase v := by
  intro u hu
  have ha := (mem_nbr.mp hu).2
  exact mem_erase.mpr ⟨ha.ne.symm,incident (mem_nbr.mpr ⟨hv,ha.symm⟩) (mem_nbr.mp hu).1⟩

theorem volume_active (G : SimpleGraph V) (S : Finset V) :
    ∑ v ∈ active G S, deg G S v = volume G S := by
  refine sum_subset (filter_subset _ _) fun v hv hne ↦ ?_
  exact le_antisymm (not_lt.mp fun hp ↦ hne (mem_active.mpr ⟨hv,hp⟩)) (by unfold deg; positivity)

theorem surplus (G : SimpleGraph V) (S : Finset V) :
    ∑ v ∈ active G S, (deg G S v - 1) = budget G S - 1 := by
  simp only [sum_sub_distrib,volume_active,budget,sum_const,nsmul_eq_mul,mul_one]
  ring

theorem budget_pos (G : SimpleGraph V) (S : Finset V) : 0 < budget G S := by
  have h : 0 ≤ ∑ v ∈ active G S, (deg G S v - 1) :=
    sum_nonneg fun _ hv ↦ sub_nonneg.mpr (count_one hv)
  rw [surplus] at h
  linarith

theorem row_bound (hv : v ∈ S) : row G S (deg G S) v ≤ budget G S := by
  by_cases h : v ∈ active G S
  · have hs : ∑ w ∈ nbr G S v, (deg G S w - 1) ≤
        ∑ w ∈ (active G S).erase v, (deg G S w - 1) :=
      sum_le_sum_of_subset_of_nonneg (neighbors hv)
        (fun _ hw _ ↦ sub_nonneg.mpr (count_one (mem_erase.mp hw).2))
    rw [sum_erase_eq_sub h, surplus,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one] at hs
    unfold row deg at *
    linarith only [hs]
  · have he : nbr G S v = ∅ := eq_empty_iff_forall_notMem.mpr fun _ hu ↦ h (incident hu hv)
    simpa [row,he] using (budget_pos G S).le

theorem norm_bound (G : SimpleGraph V) (S : Finset V) (f : V → ℝ) :
    ∑ v ∈ S, (row G S f v)^2 ≤ budget G S * ∑ v ∈ S, (f v)^2 := by
  calc
    _ ≤ form G S (deg G S) (fun v ↦ (f v)^2) := by
      refine sum_le_sum fun v _ ↦ ?_
      simpa [row,deg] using sum_mul_sq_le_sq_mul_sq (nbr G S v) (fun _ ↦ (1:ℝ)) f
    _ = _ := form_symm G S _ _
    _ ≤ _ := by
      rw [mul_sum]
      refine sum_le_sum fun v hv ↦ ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (row_bound hv) (sq_nonneg _)

theorem rayleigh (G : SimpleGraph V) (S : Finset V) (f : V → ℝ) :
    form G S f f ≤ √(budget G S) * ∑ v ∈ S, (f v)^2 := by
  let M := budget G S
  have hp := budget_pos G S
  have hu : 2*√M * form G S f f ≤ M * ∑ v ∈ S, (f v)^2 + ∑ v ∈ S, (row G S f v)^2 := by
    rw [form,mul_sum,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun v _ ↦ ?_
    have h := sq_nonneg (√M * f v - row G S f v)
    rw [sub_sq,mul_pow,Real.sq_sqrt hp.le] at h
    linarith only [h]
  apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr hp)
  rw [← mul_assoc,← sq,Real.sq_sqrt hp.le]
  unfold M at hu
  linarith only [hu,norm_bound G S f]

theorem possible (G : SimpleGraph V) (S : Finset V) :
    budget G S * (volume G S + (active G S).card) ≤ (volume G S)^2 := by
  have hd : ∀ v ∈ active G S, deg G S v ≤ ((active G S).card:ℝ)-1 := by
    intro v hv
    have h := card_le_card (neighbors (G:=G) (mem_active.mp hv).1)
    rw [card_erase_of_mem hv] at h
    have hh := card_pos.mpr (show (active G S).Nonempty from ⟨v,hv⟩)
    rw [le_sub_iff_add_le]
    unfold deg
    exact_mod_cast (show (nbr G S v).card+1 ≤ (active G S).card by omega)
  have h := sum_le_sum hd
  rw [volume_active,sum_const,nsmul_eq_mul] at h
  rw [budget]
  linarith only [h]

private theorem per_edge {x y m r : ℝ} (hx : 0 < x) (hy : 0 < y) :
    2*m*r ≤ r^2*(x*y) + m^2 * (1/x*(1/y)) := by
  field_simp
  linarith only [sq_nonneg (r*x*y-m)]

theorem total_lower (h : 0 < volume G S) : √(budget G S) ≤ total G S := by
  let f := fun v ↦ if v ∈ active G S then √(deg G S v+1) else 0
  let m := volume G S
  let r := √(budget G S)
  have hp := budget_pos G S
  have hr : 0 < r := Real.sqrt_pos.mpr hp
  have hsq : r^2 = budget G S := Real.sq_sqrt hp.le
  have hf : ∑ v ∈ S, f v ^ 2 = m + (active G S).card := by
    have hz : ∑ v ∈ active G S, f v^2 = ∑ v ∈ S, f v^2 :=
      sum_subset (filter_subset _ _) fun v _ hv ↦ by simp [f,hv]
    rw [← hz]
    calc
      _ = ∑ v ∈ active G S, (deg G S v + 1) := by
        refine sum_congr rfl fun v hv ↦ ?_
        rw [show f v = √(deg G S v+1) from if_pos hv,Real.sq_sqrt]
        unfold deg
        positivity
      _ = _ := by simp [sum_add_distrib,volume_active,m]
  have ht : 2*m*r * m ≤ r^2 * form G S f f + m^2 * total G S := by
    unfold total form
    conv_lhs => arg 2; unfold m volume
    rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun v hv ↦ ?_
    have hrow : 2*m*r * deg G S v = ∑ _ ∈ nbr G S v, 2*m*r := by simp [deg,mul_comm]
    rw [hrow,row,row,mul_sum,mul_sum,mul_sum,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun w hw ↦ ?_
    have hv' := incident hw hv
    have hw' := (mem_erase.mp (neighbors hv hw)).2
    have h1 : 0 < √(deg G S v+1) := by unfold deg; positivity
    have h2 : 0 < √(deg G S w+1) := by unfold deg; positivity
    simp only [f,if_pos hv',if_pos hw',shifted]
    exact per_edge h1 h2
  have hq := rayleigh G S f
  rw [hf] at hq
  have lim : r^2 * form G S f f ≤ r * m^2 := by
    apply le_trans (mul_le_mul_of_nonneg_left hq (sq_nonneg r))
    rw [hsq]
    change budget G S * (r * _) ≤ _
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (possible G S) hr.le
  apply le_of_mul_le_mul_left _ (pow_pos h 2)
  change m^2 * r ≤ m^2 * total G S
  linarith only [lim,ht]

#print axioms rayleigh
#print axioms total_lower

end
end RandicGap.Removal
