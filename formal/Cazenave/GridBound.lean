import Cazenave.GridProof
import Cazenave.Lift

/-! Apply the general subdivision lemma. The price row is fixed by the
maximum degree, independently of the two vertex degrees. -/
namespace RadiusGap.Grid
open Real IntegerBoxes
noncomputable section
set_option maxHeartbeats 800000

structure Valid (p : Price) (D : ℕ) : Prop where
  index : ∃ i, i ≤ 8 ∧ p = prices i
  small : p.addon ≤ 150
  costs : p.A ≤ p.C
  budget : 8*p.A + 2*p.C ≤ p.q
  wide : 2 ≤ D
  low : p.lo ≤ D
  high : D ≤ p.hi

theorem valid {i D : ℕ} (hi : i ≤ 8) (hl : (prices i).lo ≤ D)
    (hh : D ≤ (prices i).hi) : Valid (prices i) D := by
  have h : (prices i).addon ≤ 150 ∧ (prices i).A ≤ (prices i).C ∧
      8*(prices i).A + 2*(prices i).C ≤ (prices i).q ∧ 2 ≤ (prices i).lo := by
    have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 := by omega
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  exact ⟨⟨_,hi,rfl⟩,h.1,h.2.1,h.2.2.1,h.2.2.2.trans hl,hl,hh⟩

def Price.rate (p : Price) : ℝ := (unit p.q:ℝ) - 8*unit p.A - 2*unit p.C

namespace Valid
variable {p : Price} {D d x : ℕ} (h : Valid p D)
include h

theorem rate_nonneg : 0 ≤ p.rate := by
  have ha : (8:ℝ)*p.A + 2*p.C ≤ p.q := by exact_mod_cast h.budget
  unfold Price.rate unit
  push_cast
  linarith

theorem grid {k : Shape} (hd : 0 < d) (hdD : d ≤ D) (he : k.e < x) (hxD : x ≤ D) :
    Fits p k d x D := by
  have hb : Contains (domain p) (point d x D) := by
    have := h.low
    have := h.high
    have := k.e_pos
    intro i
    cases i <;> simp only [point,domain] <;> omega
  have htree : ∃ t, check (test p k) (domain p) t = true := by
    obtain ⟨i,hi,rfl⟩ := h.index
    exact checked hi k
  obtain ⟨tree,ht⟩ := htree
  suffices ha : point d x D = point d x D → Fits p k d x D from ha rfl
  refine IntegerBoxes.sound (P := fun y ↦ y = point d x D → Fits p k d x D) ?_ hb ht
  intro B y hy hk heq
  subst y
  exact leaf_sound h.small hd hdD hxD he hy hk

theorem amount_nonneg (hd : 0 < d) (hdD : d ≤ D) : 0 ≤ portion p d D :=
  (h.grid hd hdD (show Shape.tip.e < 2 by decide) h.wide).1

theorem supplement (d : ℕ) : (unit p.addon:ℝ) ≤ unit (p.sigma d) := by
  apply unit_le
  have := h.small
  unfold Price.sigma
  split_ifs <;> omega

theorem row (hd : 0 < d) (hdD : d ≤ D) {n : ℝ} (hn : n ≤ 4) (hnd : n ≤ d) :
    (unit p.q:ℝ) + n*portion p d D + (min 2 d:ℕ)*(unit (p.sigma d):ℝ)
      ≤ 2*√d - (d:ℝ)/√D := by
  have e : n*portion p d D ≤ net p d D := by
    calc
      _ ≤ ((min 4 d:ℕ):ℝ)*portion p d D := by
        apply mul_le_mul_of_nonneg_right _ (h.amount_nonneg hd hdD)
        push_cast
        exact le_min hn hnd
      _ = net p d D := mul_div_cancel₀ _ (by positivity)
  unfold net at e
  linarith

end Valid
#print axioms Valid.grid
end
end RadiusGap.Grid
