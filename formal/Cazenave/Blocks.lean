import Cazenave.TestPlane

/-! A certificate for a clique and any collection of extra edge blocks.
All estimates use the degrees in the original graph. The covering may overlap. -/
namespace CliqueTails
open SimpleGraph Finset Real RandicGap DiameterQuestion
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {K : Finset V}

def Dense (G : SimpleGraph V) (K : Finset V) :=
  ∀ u ∈ K, ∀ v ∈ K, u ≠ v → G.Adj u v

omit [DecidableRel G.Adj] in
theorem inside {x : V} (hk : Dense G K) (hx : x ∈ K) : K.erase x ⊆ nbr G univ x := by
  intro y hy
  obtain ⟨hne,hmem⟩ := mem_erase.mp hy
  exact mem_nbr.mpr ⟨mem_univ y,hk x hx y hmem hne.symm⟩

omit [DecidableRel G.Adj] in
theorem inside_degree {x : V} (hk : Dense G K) (hx : x ∈ K) :
    (K.card:ℝ)-1 ≤ deg G univ x := by
  have h := card_le_card (inside hk hx)
  rw [card_erase_of_mem hx] at h
  have hp := card_pos.mpr (show K.Nonempty from ⟨x,hx⟩)
  rw [sub_le_iff_le_add]
  unfold deg
  exact_mod_cast (show K.card ≤ (nbr G univ x).card + 1 by omega)

variable [Nontrivial V] in
theorem clique_lower (hk : Dense G K) (hn : K.Nonempty) :
    (K.card:ℝ)-1 ≤ rho G := by
  let f := fun x ↦ if x ∈ K then (1:ℝ) else 0
  have hx (v : V) (hv : v ∈ K) : (K.card:ℝ)-1 ≤ row G univ f v := by
    have h : ∑ u ∈ K.erase v, f u = (K.card:ℝ)-1 := by
      calc
        _ = ∑ _u ∈ K.erase v, (1:ℝ) := sum_congr rfl fun u hu ↦ if_pos (mem_erase.mp hu).2
        _ = _ := by simp [card_erase_of_mem hv,Nat.cast_sub (card_pos.mpr hn)]
    rw [← h]
    exact sum_le_sum_of_subset_of_nonneg (inside hk hv) (fun _ _ _ ↦ by dsimp [f]; split <;> norm_num)
  have h := BridgeRadius.top_rayleigh G f
  have norm : ∑ v, f v ^ 2 = (K.card:ℝ) := by
    simp [f,ite_pow]
  have en : (K.card:ℝ)*((K.card:ℝ)-1) ≤ form G univ f f := by
    calc
      _ = ∑ _v ∈ K, ((K.card:ℝ)-1) := by simp; ring
      _ ≤ ∑ v ∈ K, f v * row G univ f v := by
        refine sum_le_sum fun v hv ↦ ?_
        rw [show f v = 1 by exact if_pos hv,one_mul]
        exact hx v hv
      _ = _ := sum_subset (subset_univ _) (fun v _ hv ↦ by rw [show f v = 0 by exact if_neg hv,zero_mul])
  rw [norm] at h
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < K.card by exact_mod_cast card_pos.mpr hn)
  rw [mul_comm (K.card:ℝ) (rho G)]
  exact en.trans h

def cost (G : SimpleGraph V) (e : V × V) :=
  weight G univ e.1 * weight G univ e.2

omit [DecidableRel G.Adj] [DecidableEq V] in
theorem cost_nonneg (e : V × V) : 0 ≤ cost G e := by
  unfold cost weight
  positivity

omit [DecidableEq V] in
theorem directed :
    2 * index G = ∑ e : V × V, if G.Adj e.1 e.2 then cost G e else 0 := by
  rw [DiameterGap.index_eq_randic,randic,mul_div_cancel₀ _ (by norm_num : (2:ℝ)≠0)]
  simp only [form,row_full,mul_sum,Fintype.sum_prod_type,cost,mul_ite,mul_zero]

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem block_bound {E : Finset (V × V)} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ e ∈ E, (E.card:ℝ)^2 ≤ b^2*(deg G univ e.1*deg G univ e.2)) :
    ∑ e ∈ E, cost G e ≤ b := by
  by_cases he : E = ∅
  · simpa [he] using hb
  have hp : (0:ℝ) < E.card := by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr he)
  apply le_of_mul_le_mul_left _ hp
  rw [mul_sum]
  calc
    _ ≤ ∑ _e ∈ E, b := by
      refine sum_le_sum fun e he ↦ ?_
      let x := deg G univ e.1
      let y := deg G univ e.2
      have hx : 0 ≤ x := by unfold x deg; positivity
      have hy : 0 ≤ y := by unfold y deg; positivity
      have hs := Real.le_sqrt_of_sq_le (h e he)
      rw [Real.sqrt_mul (sq_nonneg b),Real.sqrt_sq hb,Real.sqrt_mul hx] at hs
      have hd : 0 < √x * √y := pos_of_mul_pos_right (hp.trans_le hs) hb
      unfold cost weight
      rw [div_mul_div_comm,one_mul,← mul_div_assoc,mul_one]
      exact (div_le_iff₀ hd).mpr hs
    _ = _ := by simp

variable {I : Type*} [Fintype I]

omit [DecidableEq V] in
theorem cost_cover (E : I → Finset (V × V)) (b : I → ℝ)
    (cover : ∀ u v, G.Adj u v → ∃ i, (u,v) ∈ E i)
    (pay : ∀ i, ∑ e ∈ E i, cost G e ≤ b i) :
    2 * index G ≤ ∑ i, b i := by
  classical
  let piece := fun (i : I) (e : V × V) ↦ if e ∈ E i then cost G e else 0
  have pn (i : I) (e : V × V) : 0 ≤ piece i e := by
    unfold piece
    split
    · exact cost_nonneg e
    · exact le_rfl
  rw [directed]
  calc
    _ ≤ ∑ e : V × V, ∑ i, piece i e := by
      refine sum_le_sum fun e _ ↦ ?_
      split
      next h =>
        obtain ⟨i,hi⟩ := cover e.1 e.2 h
        have hh := single_le_sum (f:=fun j ↦ piece j e) (fun j _ ↦ pn j e) (mem_univ i)
        rwa [show piece i e = cost G e from if_pos hi] at hh
      next => exact sum_nonneg fun i _ ↦ pn i e
    _ = ∑ i, ∑ e ∈ E i, cost G e := by
      rw [sum_comm]
      refine sum_congr rfl fun i _ ↦ ?_
      simp [piece]
    _ ≤ _ := sum_le_sum fun i _ ↦ pay i

omit [DecidableRel G.Adj] in
theorem internal_bound (hk : Dense G K) (hn : K.Nonempty) :
    ∑ e ∈ K.offDiag, cost G e ≤ K.card := by
  apply block_bound (by positivity)
  intro e he
  obtain ⟨hx,hy,_⟩ := mem_offDiag.mp he
  have hk1 : 1 ≤ K.card := card_pos.mpr hn
  have hn0 : (0:ℝ) ≤ K.card-1 := sub_nonneg.mpr (by exact_mod_cast hk1)
  have heq : (K.offDiag.card:ℝ) = K.card*((K.card:ℝ)-1) := by
    rw [offDiag_card,Nat.cast_sub (Nat.le_mul_of_pos_right _ hk1),Nat.cast_mul]
    ring
  rw [heq,mul_pow,pow_two ((K.card:ℝ)-1)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact mul_le_mul (inside_degree hk hx) (inside_degree hk hy) hn0 (hn0.trans (inside_degree hk hx))

omit [DecidableRel G.Adj] [DecidableEq V] in
theorem boundary {A B : Finset V} {q : ℝ} (hq : 0 < q)
    (h : ∀ u ∈ A, ∀ v ∈ B,
      (q*A.card*B.card)^2 ≤ deg G univ u * deg G univ v) :
    ∑ e ∈ A ×ˢ B, cost G e ≤ 1/q := by
  apply block_bound (by positivity)
  intro e he
  obtain ⟨hu,hv⟩ := mem_product.mp he
  rw [card_product,Nat.cast_mul]
  calc
    _ = (1/q)^2 * (q*A.card*B.card)^2 := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (h _ hu _ hv) (sq_nonneg _)

variable [Nontrivial V] in
theorem block_certificate (hk : Dense G K) (hn : K.Nonempty)
    (A B : I → Finset V)
    (cover : ∀ u v, G.Adj u v → (u ∈ K ∧ v ∈ K) ∨
      ∃ i, (u ∈ A i ∧ v ∈ B i) ∨ (v ∈ A i ∧ u ∈ B i))
    {q : ℝ} (hq : 0 < q)
    (h : ∀ i, ∀ u ∈ A i, ∀ v ∈ B i,
      (q*(A i).card*(B i).card)^2 ≤ deg G univ u * deg G univ v) :
    2 * index G - rho G ≤ 1 + 2 * Fintype.card I / q := by
  let E : Option (Bool × I) → Finset (V × V)
    | none => K.offDiag
    | some (false,i) => A i ×ˢ B i
    | some (true,i) => B i ×ˢ A i
  let b : Option (Bool × I) → ℝ
    | none => K.card
    | some _ => 1/q
  have H : 2*index G ≤ ∑ i, b i := by
    apply cost_cover E
    · intro u v huv
      rcases cover u v huv with hh|⟨i,hh|hh⟩
      · exact ⟨none,mem_offDiag.mpr ⟨hh.1,hh.2,huv.ne⟩⟩
      · exact ⟨some (false,i),mem_product.mpr hh⟩
      · exact ⟨some (true,i),mem_product.mpr hh.symm⟩
    · rintro (_|⟨(_|_),i⟩)
      · exact internal_bound hk hn
      · exact boundary hq (h i)
      · apply boundary hq
        intro u hu v hv
        rw [mul_right_comm,mul_comm (deg G univ u)]
        exact h i v hv u hu
  have total : ∑ i, b i = K.card + 2*Fintype.card I/q := by
    rw [Fintype.sum_option]
    simp [b]
    ring
  rw [total] at H
  linarith only [H,clique_lower hk hn]

#print axioms BridgeRadius.top_rayleigh
#print axioms clique_lower
#print axioms block_certificate

end
end CliqueTails
