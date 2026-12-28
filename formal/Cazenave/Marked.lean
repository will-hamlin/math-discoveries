import Cazenave.Second

/-! A small certificate for an upper bound on the second adjacency eigenvalue.
Remove the rank-one form of the marked set, then scale rows by positive weights. -/
namespace RandicGap.Removal
open SimpleGraph Matrix Finset
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Toggle exactly the off-diagonal entries in the square of the marked set. -/
def toggle (m : V → Bool) (i j : V) : Bool :=
  decide (i ≠ j) && (decide (G.Adj i j) != (m i && m j))

def markedRow (m : V → Bool) (w : V → ℝ) (i : V) :=
  ∑ j, if toggle G m i j then w j else 0

private theorem pair_bound (x y a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    2 * (x*y) ≤ b*(x^2/a) + a*(y^2/b) ∧
    -(2 * (x*y)) ≤ b*(x^2/a) + a*(y^2/b) := by
  constructor
  · field_simp
    nlinarith only [sq_nonneg (b*x-a*y)]
  · field_simp
    nlinarith only [sq_nonneg (b*x+a*y)]

private def pay (m : V → Bool) (w x : V → ℝ) (i j : V) :=
  (if toggle G m i j then w j else 0) * ((x i)^2 / w i)

omit [Fintype V] in
private theorem pay_pair (m : V → Bool) (w x : V → ℝ) (hw : ∀ i, 0 < w i) (i j : V) :
    2 * (x i * (G.adjMatrix ℝ i j * x j)) +
        (if j=i then 2*((m i).toNat:ℝ)*(x i)^2 else 0) ≤
      2 * (((m i).toNat:ℝ)*x i) * (((m j).toNat:ℝ)*x j) + (pay G m w x i j + pay G m w x j i) := by
  by_cases he : i=j
  · subst j
    cases hm : m i <;> simp [SimpleGraph.adjMatrix_apply,pay,toggle,hm]
    nlinarith
  have hp := pair_bound (x i) (x j) (w i) (w j) (hw i) (hw j)
  have hs : G.Adj j i ↔ G.Adj i j := G.adj_comm j i
  by_cases ha : G.Adj i j <;> cases hi : m i <;> cases hj : m j <;>
    simp [SimpleGraph.adjMatrix_apply,pay,toggle,he,Ne.symm he,hs,ha,hi,hj] <;> linarith

variable [Nontrivial V]

/-- A weighted row bound after subtracting one rank-one matrix. No eigensolver is needed. -/
theorem marked (m : V → Bool) (w : V → ℝ) (hw : ∀ i, 0 < w i) {B : ℝ}
    (h : ∀ i, markedRow G m w i ≤ (B+((m i).toNat:ℝ))*w i) : second G ≤ B := by
  let L : (V → ℝ) →ₗ[ℝ] ℝ := ∑ i, ((m i).toNat:ℝ) • LinearMap.proj i
  apply upper_second G L
  intro x hx
  have hz : ∑ j, ((m j).toNat:ℝ)*x j = 0 := by simpa [L,LinearMap.sum_apply] using hx
  have he (i : V) :
      2 * (x i * row G univ x i) + 2*((m i).toNat:ℝ)*(x i)^2 ≤
      ∑ j, pay G m w x i j + ∑ j, pay G m w x j i := by
    have H := sum_le_sum (s:=univ) fun j _ ↦ pay_pair G m w x hw i j
    simp only [sum_add_distrib,← mul_sum,hz,mul_zero,zero_add,sum_ite_eq',mem_univ,if_true] at H
    rw [full_row]
    exact H
  have ht (i : V) : ∑ j, pay G m w x i j ≤ (B+((m i).toNat:ℝ))*(x i)^2 := by
    rw [show ∑ j, pay G m w x i j = markedRow G m w i * ((x i)^2/w i) by
      simp only [markedRow,pay,sum_mul]]
    calc
      _ ≤ (B+((m i).toNat:ℝ))*w i * ((x i)^2/w i) :=
        mul_le_mul_of_nonneg_right (h i) (div_nonneg (sq_nonneg _) (hw i).le)
      _ = _ := by have := hw i; field_simp
  have H := sum_le_sum (s:=univ) fun i _ ↦ he i
  rw [sum_add_distrib,sum_add_distrib,sum_comm (f:=fun i j ↦ pay G m w x j i)] at H
  have T := sum_le_sum (s:=univ) fun i _ ↦ ht i
  simp only [add_mul,sum_add_distrib,← mul_sum] at T
  simp only [mul_assoc (2:ℝ),← mul_sum] at H
  unfold form
  linarith only [H,T]

theorem marked_strict (m : V → Bool) (w : V → ℝ) (hw : ∀ i, 0 < w i) {B : ℝ}
    (h : ∀ i, markedRow G m w i < (B+((m i).toNat:ℝ))*w i) : second G < B := by
  let f := fun i ↦ markedRow G m w i / w i - ((m i).toNat:ℝ)
  obtain ⟨u,_,hu⟩ := exists_max_image univ f univ_nonempty
  refine lt_of_le_of_lt (marked G m w hw (B:=f u) ?_) ?_
  · intro i
    exact (div_le_iff₀ (hw i)).mp (sub_le_iff_le_add.mp (hu i (mem_univ i)))
  · exact sub_lt_iff_lt_add.mpr ((div_lt_iff₀ (hw u)).mpr (h u))

#print axioms marked_strict
omit [Nontrivial V] in
theorem weighted_toggle_bound (m : V → Bool) (w x : V → ℝ) (hw : ∀ i, 0 < w i) :
    ∑ i, x i * markedRow G m x i ≤ ∑ i, markedRow G m w i * ((x i)^2 / w i) := by
  have pair (i j : V) :
      2 * (x i * (if toggle G m i j then x j else 0)) ≤ pay G m w x i j + pay G m w x j i := by
    have hs : toggle G m j i = toggle G m i j := by
      simp only [toggle,ne_comm,G.adj_comm j i,Bool.and_comm (m j) (m i)]
    rw [pay,pay,hs]
    cases toggle G m i j
    · simp
    · exact (pair_bound (x i) (x j) (w i) (w j) (hw i) (hw j)).1
  have h := sum_le_sum (s:=univ) fun i _ ↦ sum_le_sum (s:=univ) fun j _ ↦ pair i j
  simp only [← mul_sum,sum_add_distrib] at h
  rw [sum_comm (f:=fun i j ↦ pay G m w x j i)] at h
  have he (i : V) : ∑ j, pay G m w x i j = markedRow G m w i * ((x i)^2 / w i) := by
    simp only [pay,markedRow,sum_mul]
  simp only [he] at h
  unfold markedRow at *
  linarith only [h]

/- A single quadratic obstruction rules out every choice of positive weights
for a fixed marking. A non-strict row target requires a strict obstruction. -/
omit [Nontrivial V] in
theorem obstruction (m : V → Bool) (x : V → ℝ) (hx : ∃ i, x i ≠ 0) (B : ℝ)
    (h : ∑ i, (B+((m i).toNat:ℝ))*(x i)^2 ≤ ∑ i, x i * markedRow G m x i)
    (w : V → ℝ) (hw : ∀ i, 0 < w i) :
    ∃ i, (B+((m i).toNat:ℝ))*w i ≤ markedRow G m w i := by
  by_contra! hb
  obtain ⟨u,hu⟩ := hx
  have scale (i : V) : (B+((m i).toNat:ℝ))*w i * ((x i)^2 / w i) =
      (B+((m i).toNat:ℝ))*(x i)^2 := by
    have := hw i
    field_simp
  have ht := h.trans (weighted_toggle_bound G m w x hw)
  apply ht.not_gt
  refine sum_lt_sum (fun i _ ↦ ?_) ⟨u,mem_univ _,?_⟩
  · rw [← scale i]
    exact mul_le_mul_of_nonneg_right (hb i).le (div_nonneg (sq_nonneg _) (hw i).le)
  · rw [← scale u]
    exact mul_lt_mul_of_pos_right (hb u) (div_pos (sq_pos_of_ne_zero hu) (hw u))

omit [Nontrivial V] in
theorem strict_obstruction (m : V → Bool) (x : V → ℝ) (B : ℝ)
    (h : ∑ i, (B+((m i).toNat:ℝ))*(x i)^2 < ∑ i, x i * markedRow G m x i)
    (w : V → ℝ) (hw : ∀ i, 0 < w i) :
    ∃ i, (B+((m i).toNat:ℝ))*w i < markedRow G m w i := by
  by_contra! hb
  apply (h.trans_le (weighted_toggle_bound G m w x hw)).not_ge
  apply sum_le_sum
  intro i _
  have he : (B+((m i).toNat:ℝ))*w i * ((x i)^2 / w i) = (B+((m i).toNat:ℝ))*(x i)^2 := by
    have := hw i
    field_simp
  rw [← he]
  exact mul_le_mul_of_nonneg_right (hb i) (div_nonneg (sq_nonneg _) (hw i).le)

#print axioms obstruction
#print axioms strict_obstruction

omit [Nontrivial V] in
private theorem unmarked_estimate (m : V → Bool) (w : V → ℝ) (hw : ∀ i, 0 < w i) {B : ℝ}
    (h : ∀ j, markedRow G m w j ≤ (B+((m j).toNat:ℝ))*w j) (i : V) (hi : m i = false) :
    0 ≤ markedRow G m w i ∧ (G.degree i:ℝ)*w i ≤ (B+1)*markedRow G m w i := by
  have he : markedRow G m w i = ∑ j ∈ G.neighborFinset i, w j := by
    rw [markedRow,neighborFinset_eq_filter,sum_filter]
    refine sum_congr rfl fun j _ ↦ ?_
    by_cases ha : G.Adj i j
    · simp [toggle,hi,ha,ha.ne]
    · simp [toggle,hi,ha]
  rw [he]
  refine ⟨sum_nonneg fun j _ ↦ (hw j).le,?_⟩
  rw [← G.card_neighborFinset_eq_degree,← nsmul_eq_mul,← sum_const,mul_sum]
  refine sum_le_sum fun j hj ↦ ?_
  have ha := ((G.mem_neighborFinset i j).mp hj).symm
  have ht : toggle G m j i = true := by simp [toggle,hi,ha,ha.ne]
  have hv : w i ≤ markedRow G m w j := by
    unfold markedRow
    have hs := single_le_sum (f:=fun k ↦ if toggle G m j k then w k else 0)
      (fun k _ ↦ by split; exact (hw k).le; exact le_rfl) (mem_univ i)
    simpa only [ht,if_true] using hs
  refine (hv.trans (h j)).trans (mul_le_mul_of_nonneg_right ?_ (hw j).le)
  cases m j <;> simp

omit [Nontrivial V] in
theorem unmarked (m : V → Bool) (w : V → ℝ) (hw : ∀ i, 0 < w i) {B : ℝ}
    (h : ∀ j, markedRow G m w j ≤ (B+((m j).toNat:ℝ))*w j) (i : V) (hi : m i = false) :
    0 ≤ B ∧ (G.degree i:ℝ) ≤ B*(B+1) := by
  obtain ⟨h0,he⟩ := unmarked_estimate G m w hw h i hi
  have hu : markedRow G m w i ≤ B*w i := by simpa [hi] using h i
  have hb : 0 ≤ B := nonneg_of_mul_nonneg_left (h0.trans hu) (hw i)
  refine ⟨hb,le_of_mul_le_mul_right ?_ (hw i)⟩
  linarith only [he,mul_le_mul_of_nonneg_left hu (by linarith : 0 ≤ B+1)]

omit [Nontrivial V] in
theorem unmarked_strict (m : V → Bool) (w : V → ℝ) (hw : ∀ i, 0 < w i) {B : ℝ}
    (h : ∀ j, markedRow G m w j < (B+((m j).toNat:ℝ))*w j) (i : V) (hi : m i = false) :
    0 < B ∧ (G.degree i:ℝ) < B*(B+1) := by
  obtain ⟨h0,he⟩ := unmarked_estimate G m w hw (fun j ↦ (h j).le) i hi
  have hu : markedRow G m w i < B*w i := by simpa [hi] using h i
  have hb : 0 < B := pos_of_mul_pos_left (h0.trans_lt hu) (hw i).le
  refine ⟨hb,lt_of_mul_lt_mul_right ?_ (hw i).le⟩
  linarith only [he,mul_lt_mul_of_pos_left hu (by linarith : 0 < B+1)]

#print axioms unmarked
#print axioms unmarked_strict

end
end RandicGap.Removal
