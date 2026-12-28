import Cazenave.Exterior

/-!
Aggregate over outside vertices, using the smaller of the global maximum
and a local layer estimate. A path vertex with no outside edges costs zero.
-/
namespace DiameterGap
open Real Finset RandicGap
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000

variable {V : Type*}

def cap (X : Finset V) (l : V → ℤ) (d : ℝ) (v : V) :=
  min (√d) (radius X l (l v))

def share (G : SimpleGraph V) (X P : Finset V) (l : V → ℤ) (a b i : V) : ℝ :=
  (1 / costDen G P a b i) * allowance X l (l i) / deg G X i

def adjust (G : SimpleGraph V) (S P : Finset V) (v : V) (m : ℝ) : ℝ :=
  ((deg G S v-deg G P v) / √(deg G S v) - 1) / (deg G P v * m)

variable {G : SimpleGraph V} {S P X : Finset V} {l : V → ℤ} {a b v i : V} {d m : ℝ}

theorem cap_pos (X : Finset V) (l : V → ℤ) (hd : 0 < d) (v : V) :
    0 < cap X l d v := lt_min (Real.sqrt_pos.mpr hd) (radius_pos X l _)

private theorem expense {A B N : ℝ} (hm : 0 < m) (hb : 0 < B) (hn : 0 < N)
    (ha : 0 ≤ A) (h : m^2 ≤ 2+A^2) :
    (m^2-2)/(B*m*N) ≤ 1/B*A/N := by
  have hpay : m^2-2 ≤ m*A := by
    rcases le_total m A with hs|hs
    · nlinarith [mul_le_mul_of_nonneg_left hs hm.le]
    · nlinarith [mul_le_mul_of_nonneg_right hs ha]
  calc
    _ ≤ m*A/(B*m*N) := div_le_div_of_nonneg_right hpay (by positivity)
    _ = _ := by field_simp

private theorem inside (h : P ⊆ S) (hv : 1 ≤ deg G S v)
    (hm : 0 < m) (hb : ∀ u ∈ nbr G (S \ P) v, √(deg G S u) ≤ m)
    (hu : ∀ u ∈ S, 1 ≤ deg G S u) :
    1/m + deg G P v * adjust G S P v m ≤ weight G S v * row G (S \ P) (weight G S) v := by
  have hd : 0 < deg G S v := by linarith
  have hr : 1 ≤ √(deg G S v) := by
    rw [Real.le_sqrt (by norm_num) hd.le]
    simpa
  have hrow : deg G (S \ P) v * (1/m) ≤ row G (S \ P) (weight G S) v := by
    calc
      _ = ∑ _ ∈ nbr G (S \ P) v, 1/m := by rw [sum_const,nsmul_eq_mul]; rfl
      _ ≤ _ := by
        refine sum_le_sum fun u h' ↦ ?_
        have hdeg := hu u (mem_sdiff.mp (mem_nbr.mp h').1).1
        exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by linarith)) (hb u h')
  apply le_trans _ (mul_le_mul_of_nonneg_left hrow (weight_nonneg G S v))
  have hsplit := degree_split G h v
  rw [show deg G (S \ P) v = deg G S v-deg G P v by linarith,weight]
  rcases (deg_nonneg G P v).eq_or_lt with hzero|hp
  · rw [← hzero,zero_mul,add_zero,sub_zero]
    field_simp
    nlinarith [Real.sq_sqrt hd.le]
  · unfold adjust
    field_simp
    linarith

namespace Spine
variable (path : Spine G S P l a b)
include path

theorem cap_edge (hmax : ∀ u ∈ S, deg G S u ≤ d)
    {u : V} (hv : v ∈ S) (hu : u ∈ S) (hadj : G.Adj v u) :
    √(deg G S u) ≤ cap (S \ P) l d v :=
  le_min (Real.sqrt_le_sqrt (hmax u hu)) (path.edge_max hv hu hadj)

theorem pay_edge (hmax : ∀ u ∈ S, deg G S u ≤ d) (hd : 0 < d)
    (hv : v ∈ S \ P) (hv1 : 1 ≤ deg G S v) (hi : i ∈ nbr G P v) :
    chargeAt G S P i - (2 * weight G S v * weight G S i +
      adjust G S P v (cap (S \ P) l d v)) ≤ share G (S \ P) P l a b i := by
  let X := S \ P
  let m := cap X l d v
  have hvs := (mem_sdiff.mp hv).1
  obtain ⟨hip,he⟩ := mem_nbr.mp hi
  have his := path.sub hip
  have hp : 1 ≤ deg G P v := by
    unfold deg
    exact_mod_cast card_pos.mpr (show (nbr G P v).Nonempty from ⟨i,hi⟩)
  have hn : 1 ≤ deg G X i := by
    unfold deg
    exact_mod_cast card_pos.mpr (show (nbr G X i).Nonempty from ⟨v,mem_nbr.mpr ⟨hv,he.symm⟩⟩)
  have hm : 0 < m := cap_pos X l hd v
  have hb : 0 < costDen G P a b i := by unfold costDen; split <;> norm_num
  have hi1 := path.path_deg hip
  have hs : deg G S i = deg G P i + deg G X i := degree_split G path.sub i
  have ht0 : 0 < deg G S i := by linarith
  have hv0 : 0 < deg G S v := by linarith
  have hnew : (√(deg G P i))^2 + 1 ≤ (√(deg G S i))^2 := by
    rw [Real.sq_sqrt (deg_nonneg ..),Real.sq_sqrt ht0.le]
    linarith
  have hinc := incidence (path.profile hip) hp (path.off_neighbors hvs)
    (Real.sqrt_pos.mpr hv0) (Real.sqrt_pos.mpr ht0) hnew (path.cap_edge hmax hvs his he)
  rw [Real.sq_sqrt hv0.le,Real.sq_sqrt ht0.le,Real.sq_sqrt (deg_nonneg ..),
      show deg G S i - deg G P i = deg G X i by linarith] at hinc
  have h2 : m^2 ≤ 2 + (allowance X l (l i))^2 := by
    have hm' : m ≤ radius X l (l v) := min_le_right _ _
    have hh : m^2 ≤ (radius X l (l v))^2 := by nlinarith
    unfold radius at hh
    rw [Real.sq_sqrt (by linarith [pop_nonneg X l 2 (l v)])] at hh
    have hsub : pop X l 2 (l v) ≤ pop X l 3 (l i) :=
      pop_step X l 2 (path.step _ his _ hvs he.symm)
    linarith only [hh,hsub,allowance_sq X l (l i)]
  have heq : 2 * weight G S v * weight G S i = 2/(√(deg G S v)*√(deg G S i)) := by
    unfold weight
    field_simp
  rw [heq]
  exact hinc.trans (expense hm hb (by linarith : 0 < deg G X i)
    (allowance_nonneg X l (l i)) h2)

theorem pay_vertex (hmax : ∀ u ∈ S, deg G S u ≤ d) (hd : 0 < d)
    (hmin : ∀ u ∈ S, 1 ≤ deg G S u) (hv : v ∈ S \ P) :
    1/cap (S \ P) l d v - (∑ i ∈ nbr G P v, share G (S \ P) P l a b i) ≤
      weight G S v * row G (S \ P) (weight G S) v +
        ∑ i ∈ nbr G P v, (2 * weight G S v * weight G S i - chargeAt G S P i) := by
  have hvs := (mem_sdiff.mp hv).1
  have he := sum_le_sum fun i (hi : i ∈ nbr G P v) ↦ path.pay_edge hmax hd hv (hmin _ hvs) hi
  have hr := inside path.sub (hmin v hvs) (cap_pos (S \ P) l hd v)
    (fun u hu ↦ path.cap_edge hmax hvs (mem_sdiff.mp (mem_nbr.mp hu).1).1 (mem_nbr.mp hu).2) hmin
  rw [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul] at he
  rw [sum_sub_distrib]
  unfold deg at hr
  linarith only [he,hr]

theorem pay_columns (X : Finset V) :
    (∑ v ∈ X, ∑ i ∈ nbr G P v, share G X P l a b i) ≤ 5/72 * total X l := by
  rw [column G P X]
  have fb : ∀ i ∈ P, costDen G P a b i=120 ∨ costDen G P a b i=72 := by
    intro i _
    unfold costDen
    split <;> simp
  apply le_trans _ (window_bound X l P _ path.inj fb path.count_small)
  refine sum_le_sum fun i _ ↦ ?_
  have hb : 0 < costDen G P a b i := by unfold costDen; split <;> norm_num
  unfold share
  rcases (deg_nonneg G X i).eq_or_lt with h|h
  · rw [← h,zero_mul]
    exact mul_nonneg (by positivity) (allowance_nonneg X l _)
  · rw [mul_div_cancel₀ _ h.ne']

theorem cost (hmax : ∀ u ∈ S, deg G S u ≤ d) (hd : 0 < d)
    (hmin : ∀ u ∈ S, 1 ≤ deg G S u) :
    (∑ v ∈ S \ P, 1/cap (S \ P) l d v) - 5/72*total (S \ P) l ≤
    2 * randic G S - ((P.card:ℝ) - 1 + 2*√2-2) := by
  have h := sum_le_sum (fun v hv ↦ path.pay_vertex hmax hd hmin (v:=v) hv)
  rw [sum_sub_distrib] at h
  have hg := split_lower G path.sub (fun _ hi ↦ path.path_deg hi)
  rw [path.path_form] at hg
  linarith only [h,hg,path.pay_columns (S \ P)]

#print axioms cost
end Spine
end
end DiameterGap
