import Stripe

/-! The next two Grundy values for a cut at a multiple of four. -/
namespace TwoChains
noncomputable section
variable {M m n i : ℕ} {R : Cross}

def twoAt (M m : ℕ) :=
  if m < M then (if m % 4 < 2 then m+2 else m-2)
  else (if m % 2 = 0 then m+2 else m)

def threeAt (M m : ℕ) :=
  if m < M then m + 3 - 2*(m%4)
  else (if m % 4 < 2 then m+3 else m-1)

def firstTwo (M m n : ℕ) := n = min m M ∨ n = answer M m
def firstThree (M m n : ℕ) := firstTwo M m n ∨ n = twoAt M m

theorem two_lower (e : M % 4 = 0) (h : Agrees R M m) :
    grundy R m n < 2 ↔ firstTwo M m n := by
  unfold firstTwo
  rw [← zero h,← one (by omega) h]
  omega

theorem two_different (e : M % 4 = 0) (l : i < m) : twoAt M i ≠ twoAt M m := by
  unfold twoAt; split_ifs <;> omega

theorem two_free (e : M % 4 = 0) (m : ℕ) : ¬ firstTwo M m (twoAt M m) := by
  unfold firstTwo twoAt answer swap; split_ifs <;> omega

theorem two_earlier (e : M % 4 = 0) (l : n < twoAt M m) (z : ¬ firstTwo M m n) :
    ∃ i < m, ¬wall M i n ∧ n = twoAt M i := by
  by_cases b : n < M
  · refine ⟨twoAt M n,?_⟩
    unfold wall firstTwo twoAt answer swap at *
    split_ifs at * <;> omega
  · refine ⟨if n % 2 = 0 then n-2 else n,?_⟩
    unfold wall firstTwo twoAt answer swap at *
    split_ifs at * <;> omega

theorem two (e : M % 4 = 0) (h : Agrees R M m) :
    grundy R m n = 2 ↔ n = twoAt M m :=
  stripe (twoAt M) (firstTwo M) (two_lower e) (two_free e) (two_different e)
    (two_earlier e) h

theorem three_lower (e : M % 4 = 0) (h : Agrees R M m) :
    grundy R m n < 3 ↔ firstThree M m n := by
  unfold firstThree
  rw [← two_lower e h,← two e h]
  omega

theorem three_different (e : M % 4 = 0) (l : i < m) : threeAt M i ≠ threeAt M m := by
  unfold threeAt; split_ifs <;> omega

theorem three_free (e : M % 4 = 0) (m : ℕ) : ¬ firstThree M m (threeAt M m) := by
  unfold firstThree firstTwo threeAt twoAt answer swap; split_ifs <;> omega

set_option maxHeartbeats 450000 in
theorem three_earlier (e : M % 4 = 0) (l : n < threeAt M m) (z : ¬ firstThree M m n) :
    ∃ i < m, ¬wall M i n ∧ n = threeAt M i := by
  by_cases b : n < M
  · refine ⟨threeAt M n,?_⟩
    unfold wall firstThree firstTwo threeAt twoAt answer swap at *
    split_ifs at * <;> omega
  · have ml : ¬ m < M := by
      intro hm
      rw [threeAt,if_pos hm] at l
      omega
    simp only [firstThree,firstTwo,threeAt,twoAt,answer,if_neg ml] at l z
    have nl : M < n := by omega
    refine ⟨if n % 4 = 3 ∨ n % 4 = 0 then n-3 else n+1,?_⟩
    unfold wall threeAt
    split_ifs at * <;> omega

theorem three (e : M % 4 = 0) (h : Agrees R M m) :
    grundy R m n = 3 ↔ n = threeAt M m :=
  stripe (threeAt M) (firstThree M) (three_lower e) (three_free e) (three_different e)
    (three_earlier e) h

end
end TwoChains
