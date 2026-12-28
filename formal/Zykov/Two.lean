import Zykov.TwoBlocks

/-! Explicit edge counts for the two-part case. -/

namespace Zykov

/-- In the even case, split the left and right parts of a bipartite graph
at the two sizes of the prescribed complete rectangle. Block four is empty. -/
lemma four_blocks {p q h r : ℤ} (hp : 0 ≤ p) (hq : 0 ≤ q) (tot : p+q ≤ h)
    (lp : p ≤ r) (lq : q ≤ r) (up : r ≤ h) :
    Scheme p q (h-p) (h-q) 0 (q*(r-p)) ((h-p-q)*r+p*q) (p*(r-q)) 0 r := by
  refine ⟨hp,hq,by omega,by omega,le_rfl,?_,?_,?_,?_,Or.inr rfl,?_,?_,?_,?_,?_⟩
  · exact ⟨mul_nonneg hq (by omega),mul_le_mul_of_nonneg_left (by omega) hq⟩
  · refine ⟨add_nonneg (mul_nonneg (by omega) (by omega)) (mul_nonneg hp hq),?_⟩
    linarith only [mul_le_mul_of_nonneg_left up (show 0 ≤ h-p-q by omega)]
  · refine ⟨mul_nonneg hp (by omega),?_⟩
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (by omega) hp
  · simp
  all_goals ring

/-- In the odd case, a blow-up of a pentagon with slack on the middle
three block pairs. The two pairs incident with block zero are complete. -/
lemma five_blocks {k u e : ℤ} (hk : 1 ≤ k) (hu : 0 ≤ u) (he : 0 ≤ e) (he' : e ≤ 1) :
    Scheme k (k+e) (k+u+e) (k+u) (k-e) (k*(k+e)) (k*(k+2*u+e)) 0 (k*(k-e)) (2*k) := by
  refine ⟨by omega,by omega,by omega,by omega,by omega,?_,?_,?_,?_,Or.inl rfl,?_,?_,?_,?_,?_⟩
  · refine ⟨mul_nonneg (by omega) (by omega),?_⟩
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by omega) (by omega)
  · refine ⟨mul_nonneg (by omega) (by omega),?_⟩
    linarith only [mul_nonneg hu (show 0 ≤ u+e by omega)]
  · exact ⟨le_rfl,mul_nonneg (by omega) (by omega)⟩
  · exact ⟨mul_nonneg (by omega) (by omega),mul_le_mul_of_nonneg_right (by omega) (by omega)⟩
  all_goals ring

lemma odd_times {n d : ℤ} (odd : n % 2 ≠ 0) (par : (n*d) % 2 = 0) : d % 2 = 0 := by
  rw [Int.mul_emod,show n % 2 = 1 by omega,one_mul] at par
  omega

theorem two_parts (V : Type*) [Fintype V] {n d s : ℤ} (nv : (Fintype.card V : ℤ) = n)
    (lo : 2 ≤ s) (half : 2*s ≤ n) (upper : s ≤ n-d)
    (enough : n ≤ 2*(d+1)) (par : (n*d)%2 = 0)
    (odd : n%2 ≠ 0 → 5*(n-d-1) ≤ 2*n) :
    realizes V (Fin 2) d s := by
  by_cases he : n%2 = 0
  · let p := s/2
    let q := s-p
    let r := n-d-1
    let h := n/2
    have block := four_blocks (p := p) (q := q) (r := r) (h := h)
      (by unfold p; omega) (by unfold q p; omega) (by unfold q p h; omega)
      (by unfold p r; omega) (by unfold q p r; omega) (by unfold r h; omega)
    exact block.build V (by unfold h; omega) (by unfold r; omega)
      lo le_rfl (by unfold q p; omega)
  · specialize odd he
    have hd := odd_times he par
    let k := (n-d-1)/2
    let u := (n-5*k)/2
    let e := (n-5*k)%2
    have hk : 1 ≤ k := by unfold k; omega
    have hu : 0 ≤ u := by unfold u k; omega
    have he₁ : 0 ≤ e := by unfold e; omega
    have he₂ : e ≤ 1 := by unfold e; omega
    have block := five_blocks hk hu he₁ he₂
    exact block.build V (by unfold e u; omega) (by unfold k; omega)
      lo (by unfold k; omega) (by unfold k; omega)

end Zykov
