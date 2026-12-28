import Zykov.Parity

/-!
Among half-integral factors minimize the number of half-edges.
A signed change supported on fractional entries rounds its whole support.
An integral edge can be used as a connector between two odd circuits.
-/

namespace Zykov
open Finset
variable {V : Type*} [Fintype V]

/-- We store twice each edge weight. -/
structure DoubleFactor (C : Mat V) (b : V → ℤ) (A : Mat V) : Prop where
  flip : sym A
  diag : hollow A
  cap : ∀ i j, 0 ≤ A i j ∧ A i j ≤ 2 * C i j
  deg : ∀ i, row A i = 2 * b i

structure Best (C : Mat V) (b : V → ℤ) (A : Mat V) : Prop extends DoubleFactor C b A where
  best : ∀ B, DoubleFactor C b B → total (oddM A) ≤ total (oddM B)

variable {C A D E : Mat V} {b : V → ℤ}

lemma Best.mask (h : Best C b A) : Mask (oddM A) := odd_mask h.flip h.diag

lemma Best.par (h : Best C b A) (i : V) : row (oddM A) i % 2 = 0 := by
  rw [row_par,h.deg]
  omega

omit [Fintype V] in
private lemma step_bounds (m c d k z : ℤ)
    (hm : 0 ≤ m ∧ m ≤ 2*c) (hd : -(m%2) ≤ d ∧ d ≤ m%2)
    (hk : 0 ≤ k ∧ k ≤ 1) (hz : z = 1 ∨ z = -1)
    (he : k = 1 → m%2 = 0 ∧ 0 ≤ m-2*z ∧ m-2*z ≤ 2*c) :
    let x := m + z*(d-2*k)
    (0 ≤ x ∧ x ≤ 2*c) ∧ x%2 = m%2 - (if d = 0 then 0 else 1) := by
  by_cases h : k = 1
  · specialize he h
    rcases hz with rfl|rfl <;> simp only [one_mul, neg_mul] <;> split <;> omega
  · rcases hz with rfl|rfl <;> simp only [one_mul, neg_mul] <;> split <;> omega

/-- A nonempty balanced change, with an optional integral connector, would
decrease the objective. -/
lemma Best.no_change (h : Best C b A) (d : Fits (oddM A) D)
    {s : V} (hs : 0 < row (used D) s) {K : Mat V} (k : Mask K)
    {z : ℤ} (hz : z = 1 ∨ z = -1)
    (hk : ∀ i j, K i j = 1 → oddM A i j = 0 ∧ 0 ≤ A i j - 2*z ∧ A i j - 2*z ≤ 2*C i j)
    (eq : ∀ i, row D i = 2 * row K i) : False := by
  let B : Mat V := fun i j => A i j + z*(D i j - 2*K i j)
  have hb := fun i j => step_bounds _ _ _ _ _ (h.cap i j) (d.bound i j)
    (k.bit i j) hz (hk i j)
  have ho : oddM B = minus (oddM A) (used D) := by
    funext i j
    exact (hb i j).2
  have good : DoubleFactor C b B := by
    refine ⟨?_,?_,fun i j => (hb i j).1,?_⟩
    · intro i j
      simp [B,h.flip i j,d.flip i j,k.flip i j]
    · intro i
      have bd := d.bound i i
      rw [h.mask.diag] at bd
      simp [B,h.diag i,k.diag i,show D i i = 0 by omega]
    · intro i
      have e : row B i = row A i + z*(row D i - 2*row K i) := by
        simp only [B,row,sum_add_distrib,← Finset.mul_sum,sum_sub_distrib]
      rw [e,eq,h.deg]
      ring
  have := h.best B good
  rw [ho] at this
  unfold minus at this
  rw [total_sub] at this
  have := (mask_used h.mask d).row_le s
  omega

lemma Best.no_zero (h : Best C b A) (d : Fits (oddM A) D)
    {s : V} (hs : 0 < row (used D) s) (eq : ∀ i, row D i = 0) : False := by
  apply h.no_change d hs (K := fun _ _ => 0) (z := 1)
  · exact ⟨fun _ _ => rfl, fun _ => rfl, fun _ _ => by simp⟩
  · exact Or.inl rfl
  · simp
  · intro i
    rw [eq]
    simp [row]

omit [Fintype V] in
lemma Fits.expand {F : Mat V} (d : Fits F D) (e : Fits (minus F (used D)) E) :
    Fits F E := by
  refine ⟨e.flip,fun i j => ?_⟩
  have he := e.bound i j
  have := d.bound i j
  unfold minus used at he
  split at he <;> omega

omit [Fintype V] in
lemma pair_changes {F : Mat V} (hf : Mask F) (d : Fits F D)
    (e : Fits (minus F (used D)) E) {z : ℤ} (hz : z = 1 ∨ z = -1) :
    Fits F (fun i j => D i j + z * E i j) ∧
      (∀ i j, used (fun u v => D u v + z*E u v) i j = used D i j + used E i j) := by
  have hb : ∀ i j, (-(F i j) ≤ D i j + z*E i j ∧ D i j + z*E i j ≤ F i j) ∧
      used (fun u v => D u v + z*E u v) i j = used D i j + used E i j := by
    intro i j
    have := hf.bit i j
    have := d.bound i j
    have he := e.bound i j
    unfold minus used at he
    unfold used
    rcases hz with rfl|rfl <;> simp only [neg_mul,one_mul] <;>
      split at he <;> split_ifs <;> omega
  exact ⟨⟨fun i j => by simp [d.flip i j,e.flip i j],fun i j => (hb i j).1⟩,
    fun i j => (hb i j).2⟩

lemma pair_pos {F : Mat V} (hf : Mask F) (d : Fits F D)
    (e : Fits (minus F (used D)) E) {z : ℤ} (hz : z = 1 ∨ z = -1)
    {s : V} (hs : 0 < row (used D) s) :
    0 < row (used (fun i j => D i j + z*E i j)) s := by
  have he := (mask_used (d.delete hf) e).row_nn s
  have eq := (pair_changes hf d e hz).2
  simp only [row,eq,sum_add_distrib]
  exact Int.add_pos_of_pos_of_nonneg hs he

end Zykov
