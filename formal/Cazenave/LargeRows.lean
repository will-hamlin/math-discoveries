import Cazenave.LargeEdge
import Cazenave.Windows

/-! The local degree cap holds simultaneously for every neighbor.
The overlap bound will cover the expenses of all path positions. -/
namespace RadiusGap
open SimpleGraph Finset Real DiameterGap RandicGap
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {P : Finset V} {l : V → ℤ}
  {a b v i : V} {D : ℕ}

def localRoot (P : Finset V) (l : V → ℤ) (D : ℕ) (v : V) :=
  min √(D:ℝ) √(3+pop (rest P) l 2 (l v))

def largeBill (G : SimpleGraph V) (P : Finset V) (l : V → ℤ) (a b : V) :=
  bill G P l a b (1/100) (1/50) (Large.window (rest P) l)

def adjustment (G : SimpleGraph V) (P : Finset V) (v : V) (m : ℝ) :=
  ((deg G univ v - deg G P v)/√(deg G univ v) - 23/25)/(deg G P v*m)

theorem localRoot_lower (P : Finset V) (l : V → ℤ) (hD : 3 ≤ D) (v : V) :
    √3 ≤ localRoot P l D v :=
  le_min (Real.sqrt_le_sqrt (by exact_mod_cast hD))
    (Real.sqrt_le_sqrt (le_add_of_nonneg_right (pop_nonneg ..)))

theorem localRoot_pos (P : Finset V) (l : V → ℤ) (hD : 3 ≤ D) (v : V) :
    0 < localRoot P l D v := lt_of_lt_of_le (by positivity) (localRoot_lower P l hD v)

private theorem expense {m : ℝ} (hm : 0 < m) (hn : 0 < deg G (rest P) i)
    (hw : m ≤ √(3+pop (rest P) l 3 (l i))) :
    (m^2-3)/(Large.denominator (costDen G P a b i)*m*deg G (rest P) i)
      ≤ largeBill G P l a b i := by
  have hp : priceAt G P a b (1/100) (1/50) i =
      1/Large.denominator (costDen G P a b i) := by
    unfold priceAt costDen Large.denominator
    split <;> norm_num
  rw [largeBill,bill,hp]
  have hb := Large.denom_pos (costDen G P a b i)
  calc
    _ ≤ m*Large.window (rest P) l (l i) /
        (Large.denominator (costDen G P a b i)*m*deg G (rest P) i) :=
      div_le_div_of_nonneg_right (Large.density_charge (pop_nonneg ..) hm hw) (by positivity)
    _ = _ := by field_simp

namespace Frame
variable (f : Frame G P l a b)
include f

theorem local_bound (hd : Degrees G D) {u : V} (he : G.Adj v u) :
    √(deg G univ u) ≤ localRoot P l D v :=
  le_min (Real.sqrt_le_sqrt (hd.high _)) (Real.sqrt_le_sqrt (f.degree_neighbor he))

theorem inside (hd : Degrees G D) (hD : 3 ≤ D) (v : V) :
    (23/25)/localRoot P l D v + deg G P v * adjustment G P v (localRoot P l D v) ≤
      weight G univ v * row G (rest P) (weight G univ) v := by
  let m := localRoot P l D v
  have hm : 0 < m := localRoot_pos P l hD v
  have hdv : 0 < deg G univ v := by linarith only [hd.low v]
  have hr : 1 ≤ √(deg G univ v) := by
    rw [Real.le_sqrt (by norm_num) hdv.le]
    simpa using hd.low v
  have hrow : deg G (rest P) v * (1/m) ≤ row G (rest P) (weight G univ) v := by
    calc
      _ = ∑ _ ∈ nbr G (rest P) v, 1/m := by rw [sum_const,nsmul_eq_mul]; rfl
      _ ≤ _ := by
        refine sum_le_sum fun u hu ↦ ?_
        exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by linarith only [hd.low u]))
          (f.local_bound hd (mem_nbr.mp hu).2)
  apply le_trans _ (mul_le_mul_of_nonneg_left hrow (weight_nonneg G univ v))
  change (23/25)/m + deg G P v * adjustment G P v m ≤ _
  have he := off_split G P v
  rw [show deg G (rest P) v = deg G univ v - deg G P v by linarith,weight]
  rcases (deg_nonneg G P v).eq_or_lt with hzero|hp
  · rw [← hzero,zero_mul,add_zero,sub_zero]
    field_simp
    nlinarith [Real.sq_sqrt hdv.le]
  · unfold adjustment
    field_simp
    linarith

theorem large_edge (hd : Degrees G D) (hD : 3 ≤ D)
    (hv : v ∈ rest P) (hi : i ∈ nbr G P v) :
    chargeAt G univ P i - (2 * weight G univ v * weight G univ i +
      adjustment G P v (localRoot P l D v)) ≤ largeBill G P l a b i := by
  let m := localRoot P l D v
  obtain ⟨j,path⟩ := f.path
  obtain ⟨hip,he⟩ := mem_nbr.mp hi
  have hp : 1 ≤ deg G P v := by
    unfold deg
    exact_mod_cast card_pos.mpr (show (nbr G P v).Nonempty from ⟨i,hi⟩)
  have hn := off_pos hv hi
  have hm : 0 < m := localRoot_pos P l hD v
  have hm3 : 3 ≤ m^2 := (Real.sqrt_le_iff.mp (localRoot_lower P l hD v)).2
  have hs := off_split G P i
  have ht0 : 0 < deg G univ i := by linarith only [hd.low i]
  have hv0 : 0 < deg G univ v := by linarith only [hd.low v]
  have hnew : (√(deg G P i))^2 + 1 ≤ (√(deg G univ i))^2 := by
    rw [Real.sq_sqrt (deg_nonneg ..),Real.sq_sqrt ht0.le]
    linarith
  have hinc := Large.incidence (path.profile hip) hp (f.hits v)
    (Real.sqrt_pos.mpr hv0) (Real.sqrt_pos.mpr ht0) hnew (f.local_bound hd he) hm3
  rw [Real.sq_sqrt hv0.le,Real.sq_sqrt ht0.le,Real.sq_sqrt (deg_nonneg ..),
      show deg G univ i - deg G P i = deg G (rest P) i by linarith] at hinc
  have hw : m ≤ √(3+pop (rest P) l 3 (l i)) :=
    le_trans (min_le_right _ _) (Real.sqrt_le_sqrt
      (add_le_add_right (pop_step _ l 2 (f.step _ _ he.symm)) _))
  have heq : 2 * weight G univ v * weight G univ i = 2/(√(deg G univ v)*√(deg G univ i)) := by
    unfold weight
    field_simp
  rw [heq]
  exact hinc.trans (expense hm (by linarith only [hn]) hw)

theorem large_row (hd : Degrees G D) (hD : 3 ≤ D) (hv : v ∈ rest P) :
    (23/25)/localRoot P l D v - (∑ i ∈ nbr G P v, largeBill G P l a b i) ≤
      weight G univ v * row G (rest P) (weight G univ) v +
        ∑ i ∈ nbr G P v, edgeGain G P v i := by
  have he := sum_le_sum fun i (hi : i ∈ nbr G P v) ↦ f.large_edge hd hD hv hi
  have hr := f.inside hd hD v
  rw [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul] at he
  unfold edgeGain
  rw [sum_sub_distrib]
  unfold deg at hr
  linarith only [he,hr]

end Frame
end
end RadiusGap
