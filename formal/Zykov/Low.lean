import Zykov.Layout
import Zykov.RowHall

/-! The sparse endpoint. At one missing vertex the short column needs two
units per vertex. Otherwise only the short columns need one. -/

namespace Zykov
open Finset
variable {I : Type*} [Fintype I] {x y : I → ℤ} {s t k : ℤ}

def deficit (x y : I → ℤ) (k : ℤ) (i : I) := k - (x i + y i)
def weighted (x r : I → ℤ) := ∑ i, x i * r i

lemma deficit_sum (h : Layout x y s t) (k : ℤ) :
    ∑ i, deficit x y k i = (Fintype.card I : ℤ) * k - (s+t) := by
  simp [deficit,sum_sub_distrib,sum_add_distrib,h.sx,h.ty]

lemma deficit_pair (h : Layout x y s t) (near : t ≤ s + 1)
    (bit : ∀ i, 0 ≤ deficit x y k i ∧ deficit x y k i ≤ 1) :
    let r := deficit x y k
    weighted x r ≤ weighted y r ∧ weighted y r ≤ weighted x r + 1 := by
  let r := deficit x y k
  have d : ∀ i, -1 ≤ x i - y i ∧ x i - y i ≤ 1 := by
    intro i
    have := same_index_bound h.bx h.by' h.sx h.ty (by have := h.le; omega) i
    have := same_index_bound h.by' h.bx h.ty h.sx near i
    omega
  have hh := h.le
  dsimp only
  by_cases hk : k % 2 = 0
  · have e : weighted x r - weighted y r = s - t := by
      rw [← h.sx,← h.ty,← sum_sub_distrib]
      unfold weighted
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      have bi : r i = 0 ∨ r i = 1 := by have := bit i; unfold r; omega
      rcases bi with z|z
      · have eq : x i = y i := by have := d i; unfold r deficit at z; omega
        simp [z,eq]
      · simp [z]
    unfold r at e
    omega
  · have e : weighted x r = weighted y r := by
      refine sum_congr rfl fun i _ => ?_
      have bi : r i = 0 ∨ r i = 1 := by have := bit i; unfold r; omega
      rcases bi with z|z
      · simp [z]
      · have eq : x i = y i := by have := d i; unfold r deficit at z; omega
        simp [z,eq]
    unfold r at e
    omega

lemma deficit_mass (x y : I → ℤ) (k : ℤ)
    (bit : ∀ i, 0 ≤ deficit x y k i ∧ deficit x y k i ≤ 1) :
    let r := deficit x y k
    weighted x r + weighted y r = (k-1) * ∑ i, r i := by
  dsimp only [weighted]
  rw [← sum_add_distrib,Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have b := bit i
  have e : deficit x y k i = 0 ∨ deficit x y k i = 1 := by omega
  rcases e with z|z
  · simp [z]
  · simp only [z,mul_one]
    unfold deficit at z
    omega

lemma pair_le_sum {r : I → ℤ} (rn : ∀ i, 0 ≤ r i) {i j : I} (ne : i ≠ j) :
    r i + r j ≤ ∑ i, r i := by
  classical
  have e := more rn (subset_univ ({i,j} : Finset I))
  simpa [ne] using e

variable [DecidableEq I]

/-- The low endpoint on the same cells as the dense endpoint. -/
theorem low_endpoint (h : Layout x y s t) (near : t ≤ s+1) {d : ℤ}
    (enough : s+t ≤ (Fintype.card I : ℤ) * (d+1))
    (exclude : s+t ≠ (Fintype.card I : ℤ) * (d+1) - 1) :
    ∃ p : ℤ, p ≤ d ∧ cuts (cap x y) (want x y p) (want x y p) := by
  have := h.nonempty
  obtain ⟨u,_,hu⟩ := exists_max_image univ (fun i => x i + y i) univ_nonempty
  let k := x u + y u
  let a : ℤ := Fintype.card I
  let r := deficit x y k
  have ma : 3 ≤ a := h.many
  have hk : 2 ≤ k := by unfold k; have := h.xp u; have := h.yp u; omega
  have bit : ∀ i, 0 ≤ r i ∧ r i ≤ 1 := by
    intro i
    have := hu i (mem_univ i)
    have hb := h.bz u i
    dsimp only at *
    unfold r deficit k
    omega
  have tot : ∑ i, r i = a*k - (s+t) := deficit_sum h k
  have lt : ∑ i, r i < a := by
    have e : (∑ i, r i) < ∑ _ : I, (1 : ℤ) := by
      refine sum_lt_sum (fun i _ => (bit i).2) ⟨u,mem_univ u,?_⟩
      simp [r,deficit,k]
    simpa [a] using e
  change s+t ≤ a * (d+1) at enough
  change s+t ≠ a * (d+1) - 1 at exclude
  have kd : k ≤ d+1 := by
    by_contra hc
    have : a*(d+2) ≤ a*k := mul_le_mul_of_nonneg_left (by omega) (by omega)
    linarith only [enough,lt,tot,this]
  have mass : weighted x r + weighted y r = (k-1) * ∑ i, r i := deficit_mass x y k bit
  have paired : weighted x r ≤ weighted y r ∧ weighted y r ≤ weighted x r + 1 :=
    deficit_pair h near bit
  have rn := fun i => (bit i).1
  by_cases one : (∑ i, r i) = 1
  · have le : k ≤ d := by
      by_contra bad
      have e : k = d+1 := by omega
      rw [e] at tot
      omega
    refine ⟨k,le,?_⟩
    rw [one,mul_one] at mass
    have alo : 3*k ≤ a*k := mul_le_mul_of_nonneg_right ma (by omega)
    have xl : 2*(k-1) ≤ s + weighted x r := by omega
    apply low_cut_test h.xp h.yp (r := fun i => 1 + r i)
    · intro i; unfold r deficit; omega
    · intro i; have := bit i; omega
    · intro i j ne
      have := pair_le_sum rn ne
      omega
    · intro i
      have b := bit i
      have e : x i + y i = k - r i := by unfold r deficit; omega
      have er : r i = 0 ∨ r i = 1 := by omega
      rw [e]
      simp only [mul_add,mul_one,sum_add_distrib,h.sx]
      change _ ≤ s + weighted x r
      rcases er with er|er <;> rw [er] <;> linarith
    · simp only [mul_add,mul_one,sum_add_distrib,h.sx,h.ty]
      change s + weighted x r ≤ t + weighted y r
      have := h.le
      omega
  · refine ⟨k-1,by omega,?_⟩
    apply low_cut_test h.xp h.yp (r := r)
    · intro i; unfold r deficit; omega
    · exact rn
    · exact fun i _ _ => Or.inl (bit i).2
    · intro i
      change _ ≤ weighted x r
      have bi := bit i
      by_cases z : r i = 0
      · rw [z,mul_zero]
        exact sum_nonneg fun j _ => mul_nonneg (h.xp j).le (rn j)
      have ri : r i = 1 := by omega
      have w : x i + y i = k-1 := by unfold r deficit at ri; omega
      have lo : r i ≤ ∑ j, r j := single_le_sum (fun j _ => rn j) (mem_univ i)
      have lb : (k-1)*2 ≤ (k-1)*(∑ i, r i) :=
        mul_le_mul_of_nonneg_left (by omega) (by omega)
      rw [ri,mul_one,w]
      omega
    · exact paired.1

end Zykov
