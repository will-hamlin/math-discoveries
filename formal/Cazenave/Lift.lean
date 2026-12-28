import Cazenave.Enclose

/-! The box covers each feasible triple of degrees, including triples
on the boundary of adjacent leaves. -/
namespace RadiusGap.Grid
open Real IntegerBoxes
noncomputable section
set_option maxHeartbeats 900000

def Block.line (r : Block) (p : Price) (k : Shape) (z : ℝ) : ℝ :=
  (r.base p:ℝ) / (min 4 r.b:ℕ) + 1/(up r.h:ℝ) + (z-1)*2/(up r.b:ℝ) -
    z*(r.loss k:ℝ) + (r.bonus p k:ℝ)

theorem Block.cast_gain (r : Block) (p : Price) (k : Shape) (z : ℚ)
    (h : 0 ≤ r.gain p k z) : 0 ≤ r.line p k (z:ℝ) := by
  have hc := (Rat.cast_le (K:=ℝ)).mpr h
  unfold Block.gain at hc
  unfold Block.line
  push_cast at hc ⊢
  exact hc

theorem Block.between {r : Block} {p : Price} {k : Shape}
    (hu : 0 ≤ r.gain p k r.left) (hv : 0 ≤ r.gain p k r.right)
    {z : ℝ} (h : (r.left:ℝ) ≤ z ∧ z ≤ (r.right:ℝ)) : 0 ≤ r.line p k z := by
  let c := 2/(up r.b:ℝ) - r.loss k
  have hd (x y : ℝ) : r.line p k x - r.line p k y = (x-y)*c := by
    unfold Block.line c
    ring
  rcases le_total 0 c with hp|hn
  · linarith only [hd z r.left, mul_nonneg (sub_nonneg.mpr h.1) hp,r.cast_gain _ _ _ hu]
  · linarith only [hd z r.right, mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h.2) hn,
      r.cast_gain _ _ _ hv]

/-- The two statements needed when a row has no incidences and when it has at least one. -/
def Fits (p : Price) (k : Shape) (d x D : ℕ) : Prop :=
  0 ≤ portion p d D ∧
  0 ≤ portion p d D + 1/√D + (√D/√x-1)*2/√d -
    √D/√x*(k.W/(√x+√k.e)) + ((unit (k.extra p d):ℝ) + (unit (k.cost p):ℝ) *
      max 1 (((d-3:ℕ):ℝ)/((x:ℝ)-k.e)))

theorem Inside.fits {k : Shape} {d x D : ℕ} {r : Block} (h : Inside k d x D r)
    {p : Price} (hp : p.addon ≤ 150) (h0 : 0 ≤ r.base p)
    (hu : 0 ≤ r.gain p k r.left) (hv : 0 ≤ r.gain p k r.right) :
    Fits p k d x D := by
  have hd := h.a1.trans_le h.ad
  have hD := hd.trans_le h.dD
  have hx := k.e_pos.trans (h.x1.trans_le h.xx)
  have h0' : 0 ≤ (r.base p:ℝ) := by exact_mod_cast h0
  have hnet := h0'.trans (h.base_bound hp)
  have hv₁ : (r.base p:ℝ) / (min 4 r.b:ℕ) ≤ portion p d D := by
    apply div_le_div₀ hnet (h.base_bound hp) (by positivity)
    exact_mod_cast min_le_min le_rfl h.db
  have hz : 1 ≤ √(D:ℝ)/√x := (one_le_div (by positivity)).mpr (sqrt_mono h.xD)
  refine ⟨div_nonneg hnet (by positivity), (Block.between hu hv h.z_bounds).trans ?_⟩
  apply add_le_add _ (h.bonus_bound hp)
  apply sub_le_sub _ (mul_le_mul_of_nonneg_left h.loss_bound (by positivity))
  apply add_le_add _ (div_le_div_of_nonneg_left
    (mul_nonneg (sub_nonneg.mpr hz) (by norm_num)) (by positivity) (up_of_le h.db))
  exact add_le_add hv₁ (div_le_div_of_nonneg_left zero_le_one (by positivity) (up_of_le h.Dh))

def point (d x D : ℕ) : Axis → ℕ
  | .row => d
  | .path => x
  | .cap => D

theorem leaf_sound {k : Shape} {d x D : ℕ} {B : Box Axis} {p : Price}
    (hp : p.addon ≤ 150) (hd : 0 < d) (hdD : d ≤ D) (hxD : x ≤ D) (he : k.e < x)
    (hB : Contains B (point d x D)) (ht : test p k B = true) : Fits p k d x D := by
  have h := clip_inside hd (hB .row) hdD (hB .path) hxD (hB .cap) he
  have hn := And.intro (he.trans_le h.xy) (h.lD.trans h.Dh)
  simp only [test,if_pos hn,decide_eq_true_eq] at ht
  exact h.fits hp ht.1 ht.2.1 ht.2.2

end
end RadiusGap.Grid
