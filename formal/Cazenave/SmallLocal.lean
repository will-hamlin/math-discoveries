import Cazenave.Bands
import Cazenave.GridBound

/-! One incident edge in the finite range. The count of outside neighbors
is the denominator shared by all edges in a column. -/
namespace RadiusGap
open SimpleGraph Finset Real DiameterGap RandicGap Grid
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {P : Finset V} {l : V → ℤ}
  {a b v i : V} {D : ℕ} {p : Price}

def reserve (G : SimpleGraph V) (D : ℕ) (v : V) : ℝ := 2*weight G univ v - 1/√D

def finiteBill (G : SimpleGraph V) (P : Finset V) (l : V → ℤ) (a b : V) (p : Price) :=
  bill G P l a b (unit p.A) (unit p.C) (pop (rest P) l 2)

def extraAt (G : SimpleGraph V) (P : Finset V) (a b : V) (p : Price) (v i : V) : ℝ :=
  if i ∈ special G P a b then unit (p.sigma (count G v)) else 0

omit [Fintype V] in
theorem classify {j : V → ℤ} (path : Spine G P P j a b) (hi : i ∈ P) :
    ∃ k : Shape, (k.e:ℝ) = deg G P i ∧ k.W = 2*pathWeight G P i ∧
      (k = .near ↔ i ∈ special G P a b) := by
  have e := Real.sq_sqrt (deg_nonneg G P i)
  have ordinary (h : costDen G P a b i = 120) : i ∉ special G P a b := by
    intro hh
    norm_num [costDen,hh] at h
  rcases path.profile hi with ⟨h,h₁,h₂⟩ | ⟨h,hs⟩
  · rw [h] at e
    refine ⟨.tip,?_,h₁.symm,?_⟩
    · simpa [Shape.e] using e
    · simp [ordinary h₂]
  · rw [h,Real.sq_sqrt (by norm_num)] at e
    rcases hs with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · exact ⟨.middle,by simpa [Shape.e] using e,by simp [Shape.W,h₁],by simp [ordinary h₂]⟩
    have hn : i ∈ special G P a b := by
      by_contra hc
      norm_num [costDen,hc] at h₂
    exact ⟨.near,by simpa [Shape.e] using e,h₁.symm,by simp [hn]⟩

omit [Fintype V] in
private theorem cost_scale {d x e : ℕ} {W : ℝ}
    (he : e < x) (hd : (d:ℝ) ≤ 3+W) (hw : (x:ℝ)-e ≤ W) :
    max 1 (((d-3:ℕ):ℝ)/((x:ℝ)-e)) ≤ W/((x:ℝ)-e) := by
  have hx : 0 < (x:ℝ)-e := sub_pos.mpr (by exact_mod_cast he)
  refine max_le ((one_le_div hx).mpr hw) (div_le_div_of_nonneg_right ?_ hx.le)
  by_cases h : 3 ≤ d
  · rw [Nat.cast_sub h,Nat.cast_ofNat]
    linarith
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge h),Nat.cast_zero]
    exact hx.le.trans hw

namespace Frame
variable (f : Frame G P l a b)
include f

theorem local_cost {k : Shape} (he : (k.e:ℝ) = deg G P i)
    (hn : k = .near ↔ i ∈ special G P a b)
    (hv : v ∈ rest P) (hi : i ∈ nbr G P v) (p : Price) :
    (unit (k.extra p (count G v)):ℝ) + (unit (k.cost p):ℝ) *
      max 1 (((count G v-3:ℕ):ℝ) / (deg G univ i - k.e)) ≤
      extraAt G P a b p v i + finiteBill G P l a b p i := by
  have hsplit : deg G univ i - k.e = deg G (rest P) i := by rw [off_split G P i,he]; ring
  have hx : k.e < count G i := by
    have e : (k.e:ℝ) < deg G univ i := by linarith only [hsplit,off_pos hv hi]
    unfold deg at e
    exact_mod_cast e
  have hw : deg G univ i - k.e ≤ pop (rest P) l 2 (l i) := by rw [hsplit]; exact f.off_window₂ _
  have h : max 1 (((count G v-3:ℕ):ℝ) / (deg G univ i - k.e)) ≤
      pop (rest P) l 2 (l i) / deg G (rest P) i := by
    rw [← hsplit]
    exact cost_scale hx (f.degree_neighbor (mem_nbr.mp hi).2.symm) hw
  have he₁ : (unit (k.extra p (count G v)):ℝ) = extraAt G P a b p v i := by
    simp only [Shape.extra,extraAt,hn]
    split <;> simp [unit]
  have he₂ : (unit (k.cost p):ℝ) = priceAt G P a b (unit p.A) (unit p.C) i := by
    simp only [Shape.cost,priceAt,hn]
    split <;> rfl
  rw [he₁,finiteBill,bill,← he₂,mul_div_assoc]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h (unit_nonneg _))

theorem local_fit (hd : Degrees G D) (hp : Valid p D)
    (hv : v ∈ rest P) (hi : i ∈ nbr G P v) :
    reserve G D v ≤ √D*edgeGain G P v i + portion p (count G v) D +
      (extraAt G P a b p v i + finiteBill G P l a b p i) := by
  obtain ⟨j,path⟩ := f.path
  obtain ⟨k,he,hw,hn⟩ := classify path (mem_nbr.mp hi).1
  have hx : k.e < count G i := by
    have h : (k.e:ℝ) < deg G univ i := by
      linarith only [he,off_split G P i,off_pos hv hi]
    unfold deg at h
    exact_mod_cast h
  have h := (hp.grid (hd.positive v) (hd.bound v) hx (hd.bound i)).2
  have hfee := f.local_cost he hn hv hi p
  have h1 : (count G i:ℝ) = deg G univ i := rfl
  have h2 : (count G v:ℝ) = deg G univ v := rfl
  rw [h1,h2,hw] at h
  have h₁ : 0 < √(deg G univ i) := Real.sqrt_pos.mpr (by linarith only [hd.low i])
  have hn' : 0 < √(deg G univ i)+√(deg G P i) :=
    add_pos_of_pos_of_nonneg h₁ (sqrt_nonneg _)
  have e : √D / √(deg G univ i) * (2*pathWeight G P i/(√(deg G univ i) + √k.e)) =
      √D * chargeAt G univ P i := by
    rw [he,chargeAt]
    field_simp
  have ee : (√(D:ℝ)/√(deg G univ i) - 1)*2/√(deg G univ v) =
      √D*(2*weight G univ v*weight G univ i) - 2*weight G univ v := by
    unfold weight
    ring
  rw [e,ee] at h
  unfold reserve edgeGain
  linarith only [h,hfee]

end Frame
end
end RadiusGap
