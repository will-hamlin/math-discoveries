import Cazenave.Tiles

/-! Lift one rational leaf test to an interval estimate over the reals. -/
namespace RadiusGap.Grid
open Real IntegerBoxes
noncomputable section
set_option maxHeartbeats 700000

theorem down_pos {n : ℕ} (hn : 0 < n) : 0 < (down n:ℝ) := by
  have h : 0 < floorRoot n := Nat.sqrt_pos.mpr (by positivity)
  unfold down
  push_cast
  positivity

theorem down_le (n : ℕ) : (down n:ℝ) ≤ √n := by
  have h : (floorRoot n:ℝ)^2 ≤ n*1000000^2 := by
    exact_mod_cast Nat.sqrt_le' (n*1000000^2)
  unfold down
  push_cast
  rw [Real.le_sqrt (by positivity) (by positivity)]
  linarith

theorem le_up (n : ℕ) : √n ≤ (up n:ℝ) := by
  have h : (n:ℝ)*1000000^2 < ((floorRoot n:ℝ)+1)^2 := by
    exact_mod_cast Nat.lt_succ_sqrt' (n*1000000^2)
  unfold up
  push_cast
  rw [Real.sqrt_le_iff]
  exact ⟨by positivity,by linarith⟩

theorem sqrt_mono {a b : ℕ} (h : a ≤ b) : √(a:ℝ) ≤ √b :=
  Real.sqrt_le_sqrt (by exact_mod_cast h)

theorem down_of_le {a b : ℕ} (h : a ≤ b) : (down a:ℝ) ≤ √b :=
  (down_le a).trans (sqrt_mono h)

theorem up_of_le {a b : ℕ} (h : a ≤ b) : √a ≤ (up b:ℝ) :=
  (sqrt_mono h).trans (le_up b)

theorem unit_nonneg (n : ℕ) : 0 ≤ (unit n:ℝ) := by
  unfold unit
  push_cast
  positivity

theorem unit_le {n m : ℕ} (h : n ≤ m) : (unit n:ℝ) ≤ (unit m:ℝ) := by
  unfold unit
  push_cast
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num)

theorem Price.sigma_le {p : Price} (hp : p.addon ≤ 150) {a b : ℕ} (h : a ≤ b) :
    p.sigma a ≤ p.sigma b := by
  unfold sigma
  split_ifs <;> omega

theorem Shape.extra_le (k : Shape) {p : Price} (hp : p.addon ≤ 150)
    {a b : ℕ} (h : a ≤ b) : k.extra p a ≤ k.extra p b := by
  unfold extra
  split
  · exact Price.sigma_le hp h
  · exact le_rfl

theorem Shape.e_pos (k : Shape) : 0 < k.e := by cases k <;> decide

def Shape.W : Shape → ℝ
  | .tip => √2
  | .middle => 2
  | .near => 1 + √2

theorem Shape.W_nonneg (k : Shape) : 0 ≤ k.W := by cases k <;> simp only [W] <;> positivity

theorem Shape.width_bound (k : Shape) : k.W ≤ (width k:ℝ) := by
  have h : √2 ≤ (up 2:ℝ) := by simpa using le_up 2
  cases k <;> simp only [W,width] <;> push_cast <;> linarith

structure Inside (k : Shape) (d x D : ℕ) (r : Block) : Prop where
  a1 : 0 < r.a
  ad : r.a ≤ d
  db : d ≤ r.b
  dD : d ≤ D
  x1 : k.e < r.x
  xx : r.x ≤ x
  xy : x ≤ r.y
  xD : x ≤ D
  al : r.a ≤ r.l
  lD : r.l ≤ D
  Dh : D ≤ r.h

theorem clip_inside {B : Box Axis} {k : Shape} {d x D : ℕ}
    (ha : 0 < d)
    (hd : (B .row).1 ≤ d ∧ d ≤ (B .row).2) (hdD : d ≤ D)
    (hx : (B .path).1 ≤ x ∧ x ≤ (B .path).2) (hxD : x ≤ D)
    (hD : (B .cap).1 ≤ D ∧ D ≤ (B .cap).2) (he : k.e < x) :
    Inside k d x D (clip k B) := by
  constructor <;> (try simp only [clip]) <;> omega

def net (p : Price) (d D : ℕ) : ℝ :=
  2*√d - (d:ℝ)/√D - unit p.q - (min 2 d:ℕ)*(unit (p.sigma d):ℝ)

def portion (p : Price) (d D : ℕ) : ℝ := net p d D / (min 4 d:ℕ)

namespace Inside
variable {k : Shape} {d x D : ℕ} {r : Block} (h : Inside k d x D r)
include h

theorem z_bounds : (r.left:ℝ) ≤ √D/√x ∧ √D/√x ≤ (r.right:ℝ) := by
  have hx := k.e_pos.trans (h.x1.trans_le h.xx)
  have hdx : 0 < √(x:ℝ) := by positivity
  unfold Block.left Block.right
  push_cast
  exact ⟨max_le ((one_le_div hdx).mpr (sqrt_mono h.xD))
      (div_le_div₀ (sqrt_nonneg _) (down_of_le h.lD) hdx (up_of_le h.xy)),
    div_le_div₀ ((sqrt_nonneg _).trans (le_up r.h)) (up_of_le h.Dh)
      (down_pos (k.e_pos.trans h.x1)) (down_of_le h.xx)⟩

theorem loss_bound : k.W/(√x+√k.e) ≤ (r.loss k:ℝ) := by
  unfold Block.loss
  push_cast
  exact div_le_div₀ (k.W_nonneg.trans k.width_bound) k.width_bound
    (add_pos (down_pos (k.e_pos.trans h.x1)) (down_pos k.e_pos))
    (add_le_add (down_of_le h.xx) (down_le _))

theorem base_bound {p : Price} (hp : p.addon ≤ 150) : (r.base p:ℝ) ≤ net p d D := by
  have hl := down_pos (h.a1.trans_le h.al)
  have hD := hl.trans_le (down_of_le h.lD)
  have hmono : 2*√(r.a:ℝ) - r.a/√D ≤ 2*√d - d/√D := by
    have e := mul_nonneg (sub_nonneg.mpr (sqrt_mono h.ad))
      (sub_nonneg.mpr (show √(d:ℝ)+√r.a ≤ 2*√D by
        linarith only [sqrt_mono h.dD,sqrt_mono h.ad]))
    field_simp
    linarith only [e,Real.sq_sqrt (show 0 ≤ (r.a:ℝ) by positivity),
      Real.sq_sqrt (show 0 ≤ (d:ℝ) by positivity)]
  have e₁ : 2*(down r.a:ℝ) - r.a/(down r.l:ℝ) ≤ 2*√d - d/√D :=
    le_trans (sub_le_sub (mul_le_mul_of_nonneg_left (down_le _) (by norm_num))
      (div_le_div_of_nonneg_left (by positivity) hl (down_of_le h.lD))) hmono
  unfold Block.base net
  push_cast
  apply sub_le_sub (sub_le_sub e₁ le_rfl)
  exact mul_le_mul (min_le_min le_rfl (by exact_mod_cast h.db))
    (unit_le (Price.sigma_le hp h.db)) (unit_nonneg _) (by positivity)

theorem bonus_bound {p : Price} (hp : p.addon ≤ 150) :
    (r.bonus p k:ℝ) ≤ (unit (k.extra p d):ℝ) + (unit (k.cost p):ℝ) *
      max 1 (((d-3:ℕ):ℝ)/((x:ℝ)-k.e)) := by
  have hxe : (k.e:ℝ) < x := by exact_mod_cast h.x1.trans_le h.xx
  have hxy : (x:ℝ) ≤ r.y := by exact_mod_cast h.xy
  unfold Block.bonus
  push_cast
  apply add_le_add (unit_le (k.extra_le (p:=p) hp h.ad))
  exact mul_le_mul_of_nonneg_left (max_le_max le_rfl (div_le_div₀ (by positivity)
    (by exact_mod_cast Nat.sub_le_sub_right h.ad 3)
    (sub_pos.mpr hxe) (sub_le_sub hxy le_rfl))) (unit_nonneg _)

end Inside

end
end RadiusGap.Grid
