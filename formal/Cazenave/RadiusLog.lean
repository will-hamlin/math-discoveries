import Cazenave.LogRanges
import Cazenave.GridBound

/-! The rational intervals in log_ranges.py cover the square roots of
all integer maximum degrees. A separate row covers the whole tail. -/
namespace RadiusGap
open Real Grid LogPolynomial
noncomputable section
set_option maxHeartbeats 1800000

def Sufficient (D : ℕ) (α β : ℝ) : Prop :=
  4*√D*log √D < β - α + 207/250*√D + α*(√D)^2

theorem sufficient {D : ℕ} {α β H : ℝ} (hD : 0 < D) (h : Sufficient D α β)
    (hg : α*((D:ℝ)-1) + β ≤ √D * H) :
    2*log D < 2*√2-2+H := by
  have ht : 0 < √(D:ℝ) := by positivity
  have hs : (207:ℝ)/250 ≤ 2*√2-2 := by
    have : 707/500 ≤ √(2:ℝ) := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]
      norm_num
    linarith
  unfold Sufficient at h
  rw [Real.log_sqrt (by positivity),Real.sq_sqrt (by positivity)] at h
  apply lt_of_mul_lt_mul_left _ ht.le
  linarith only [hg,h,mul_le_mul_of_nonneg_left hs ht.le]

theorem finite_log {D : ℕ} (hD : 2 ≤ D) (hhi : D ≤ 323) :
    ∃ p : Price, Valid p D ∧ Sufficient D p.rate (unit p.addon) := by
  have e : (2 ≤ D ∧ D ≤ 2) ∨
      (3 ≤ D ∧ D ≤ 3) ∨
      (4 ≤ D ∧ D ≤ 4) ∨
      (5 ≤ D ∧ D ≤ 5) ∨
      (6 ≤ D ∧ D ≤ 6) ∨
      (7 ≤ D ∧ D ≤ 12) ∨
      (13 ≤ D ∧ D ≤ 60) ∨
      (61 ≤ D ∧ D ≤ 190) ∨
      (191 ≤ D ∧ D ≤ 323) := by omega
  rcases e with e|e|e|e|e|e|e|e|e
  · refine ⟨prices 0,valid (by decide) e.1 e.2,?_⟩
    have hl : (2:ℝ) ≤ D := by exact_mod_cast e.1
    have hu : (D:ℝ) ≤ 2 := by exact_mod_cast e.2
    have h := Case0.logBound0 √D
      ((Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith only [hl]))
      (Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith only [hu]⟩)
    norm_num [Sufficient,Price.rate,prices,unit] at h ⊢
    exact h
  · refine ⟨prices 1,valid (by decide) e.1 e.2,?_⟩
    have hl : (3:ℝ) ≤ D := by exact_mod_cast e.1
    have hu : (D:ℝ) ≤ 3 := by exact_mod_cast e.2
    have h := Case1.logBound1 √D
      ((Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith only [hl]))
      (Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith only [hu]⟩)
    norm_num [Sufficient,Price.rate,prices,unit] at h ⊢
    exact h
  · refine ⟨prices 2,valid (by decide) e.1 e.2,?_⟩
    have hl : (4:ℝ) ≤ D := by exact_mod_cast e.1
    have hu : (D:ℝ) ≤ 4 := by exact_mod_cast e.2
    have h := Case2.logBound2 √D
      ((Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith only [hl]))
      (Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith only [hu]⟩)
    norm_num [Sufficient,Price.rate,prices,unit] at h ⊢
    exact h
  · refine ⟨prices 3,valid (by decide) e.1 e.2,?_⟩
    have hl : (5:ℝ) ≤ D := by exact_mod_cast e.1
    have hu : (D:ℝ) ≤ 5 := by exact_mod_cast e.2
    have h := Case3.logBound3 √D
      ((Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith only [hl]))
      (Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith only [hu]⟩)
    norm_num [Sufficient,Price.rate,prices,unit] at h ⊢
    exact h
  · refine ⟨prices 4,valid (by decide) e.1 e.2,?_⟩
    have hl : (6:ℝ) ≤ D := by exact_mod_cast e.1
    have hu : (D:ℝ) ≤ 6 := by exact_mod_cast e.2
    have h := Case4.logBound4 √D
      ((Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith only [hl]))
      (Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith only [hu]⟩)
    norm_num [Sufficient,Price.rate,prices,unit] at h ⊢
    exact h
  · refine ⟨prices 5,valid (by decide) e.1 e.2,?_⟩
    have hl : (7:ℝ) ≤ D := by exact_mod_cast e.1
    have hu : (D:ℝ) ≤ 12 := by exact_mod_cast e.2
    have h := Case5.logBound5 √D
      ((Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith only [hl]))
      (Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith only [hu]⟩)
    norm_num [Sufficient,Price.rate,prices,unit] at h ⊢
    exact h
  · refine ⟨prices 6,valid (by decide) e.1 e.2,?_⟩
    have hl : (13:ℝ) ≤ D := by exact_mod_cast e.1
    have hu : (D:ℝ) ≤ 60 := by exact_mod_cast e.2
    have h := Case5.logBound5 √D
      ((Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith only [hl]))
      (Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith only [hu]⟩)
    norm_num [Sufficient,Price.rate,prices,unit] at h ⊢
    exact h
  · refine ⟨prices 7,valid (by decide) e.1 e.2,?_⟩
    have hl : (61:ℝ) ≤ D := by exact_mod_cast e.1
    have hu : (D:ℝ) ≤ 190 := by exact_mod_cast e.2
    have h := Case6.logBound6 √D
      ((Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith only [hl]))
      (Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith only [hu]⟩)
    norm_num [Sufficient,Price.rate,prices,unit] at h ⊢
    exact h
  · refine ⟨prices 8,valid (by decide) e.1 e.2,?_⟩
    have hl : (191:ℝ) ≤ D := by exact_mod_cast e.1
    have hu : (D:ℝ) ≤ 323 := by exact_mod_cast e.2
    have h := Case7.logBound7 √D
      ((Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith only [hl]))
      (Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith only [hu]⟩)
    norm_num [Sufficient,Price.rate,prices,unit] at h ⊢
    exact h

theorem tail_log {D : ℕ} (hD : 324 ≤ D) : Sufficient D (61/100) 0 := by
  have hl : (324:ℝ) ≤ D := by exact_mod_cast hD
  have h := Case8.logBound8 √D
    ((Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith only [hl]))
  unfold Sufficient
  linarith only [h]

#print axioms finite_log
#print axioms tail_log
end
end RadiusGap
