import Cazenave.Frame
import Cazenave.Exterior

/-! Bounds common to the finite and unbounded degree ranges. -/
namespace RadiusGap
open SimpleGraph Finset Real DiameterGap RandicGap
open scoped Classical
noncomputable section
set_option maxHeartbeats 850000

variable {V : Type*} [Fintype V]

abbrev rest (P : Finset V) := univ \ P
abbrev count (G : SimpleGraph V) (v : V) := (nbr G univ v).card

structure Degrees (G : SimpleGraph V) (D : ℕ) : Prop where
  low : ∀ v, 1 ≤ deg G univ v
  high : ∀ v, deg G univ v ≤ D

variable {G : SimpleGraph V} {D : ℕ} {P : Finset V} {l : V → ℤ} {a b v i : V}

theorem Degrees.positive (h : Degrees G D) (v : V) : 0 < count G v := by
  have hv := h.low v
  unfold deg at hv
  exact_mod_cast hv

theorem Degrees.bound (h : Degrees G D) (v : V) : count G v ≤ D := by
  have hv := h.high v
  unfold deg at hv
  exact_mod_cast hv

theorem off_pos (hv : v ∈ rest P) (hi : i ∈ nbr G P v) : 1 ≤ deg G (rest P) i := by
  unfold deg
  exact_mod_cast card_pos.mpr (show (nbr G (rest P) i).Nonempty from
    ⟨v,mem_nbr.mpr ⟨hv,(mem_nbr.mp hi).2.symm⟩⟩)

theorem off_split (G : SimpleGraph V) (P : Finset V) (v : V) :
    deg G univ v = deg G P v + deg G (rest P) v := degree_split G (subset_univ P) v

omit [Fintype V] in
theorem pop_le_card (X : Finset V) (l : V → ℤ) (r j : ℤ) : pop X l r j ≤ X.card := by
  unfold pop
  exact_mod_cast card_filter_le _ _

omit [Fintype V] in
theorem band_count (l : V → ℤ) (v : V) (I : Finset ℤ) (r : ℤ) (hr : 0 ≤ r) :
    ((I.filter fun j ↦ Close r j (l v)).card:ℝ) ≤ 2*r + 1 := by
  have hs : I.filter (fun j ↦ Close r j (l v)) ⊆ Icc (l v-r) (l v+r) :=
    fun _ hj ↦ mem_Icc.mpr (mem_filter.mp hj).2.symm
  have h := card_le_card hs
  rw [Int.card_Icc] at h
  have ha : (((I.filter fun j ↦ Close r j (l v)).card:ℤ)) ≤ 2*r+1 := by omega
  exact_mod_cast ha

omit [Fintype V] in
theorem pop_total (X : Finset V) (l : V → ℤ) (I : Finset ℤ) :
    (∑ i ∈ I, pop X l 2 i) ≤ 5*(X.card:ℝ) := by
  have e (i : ℤ) : pop X l 2 i = ∑ v ∈ X, if Close 2 i (l v) then (1:ℝ) else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    rfl
  simp_rw [e]
  rw [sum_comm, mul_comm, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun v _ ↦ ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact (band_count l v I 2 (by norm_num)).trans (by norm_num)

namespace Frame
variable (f : Frame G P l a b)
include f

theorem off_window (v : V) : deg G (rest P) v ≤ pop (rest P) l 1 (l v) := by
  have h : nbr G (rest P) v ⊆ (rest P).filter (fun u ↦ Close 1 (l v) (l u)) := by
    intro u hu
    obtain ⟨hh,he⟩ := mem_nbr.mp hu
    exact mem_filter.mpr ⟨hh,f.step _ _ he⟩
  unfold deg pop
  exact_mod_cast card_le_card h

theorem off_window₂ (v : V) : deg G (rest P) v ≤ pop (rest P) l 2 (l v) :=
  (f.off_window v).trans (pop_step _ l 1 (show Close 1 (l v) (l v) by unfold Close; omega))

theorem degree_level (v : V) : deg G univ v ≤ 3 + pop (rest P) l 1 (l v) := by
  rw [off_split G P v]
  by_cases h : v ∈ P
  · obtain ⟨_,path⟩ := f.path
    have h2 : deg G P v ≤ 2 := by rw [path.path _ h]; split <;> norm_num
    linarith only [h2,f.off_window v]
  have hs : insert v (nbr G (rest P) v) ⊆ (rest P).filter (fun u ↦ Close 1 (l v) (l u)) := by
    intro u hu
    rcases mem_insert.mp hu with rfl|hu
    · exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,h⟩,by unfold Close; omega⟩
    · exact mem_filter.mpr ⟨(mem_nbr.mp hu).1,f.step _ _ (mem_nbr.mp hu).2⟩
  have hc := card_le_card hs
  rw [card_insert_of_notMem (fun hh ↦ G.irrefl (mem_nbr.mp hh).2)] at hc
  have h3 : deg G (rest P) v + 1 ≤ pop (rest P) l 1 (l v) := by
    unfold deg pop
    exact_mod_cast hc
  linarith only [h3,f.hits v]

theorem degree_neighbor {u : V} (he : G.Adj v u) :
    deg G univ u ≤ 3 + pop (rest P) l 2 (l v) :=
  (f.degree_level u).trans (add_le_add_right (pop_step _ l 1 (f.step _ _ he)) _)

omit [Fintype V] in
theorem two_per_level (g : ℤ → ℝ) (hg : ∀ i, 0 ≤ g i) (I : Finset ℤ)
    (hs : P.image l ⊆ I) : (∑ i ∈ P, g (l i)) ≤ 2 * ∑ j ∈ I, g j := by
  have h : (∑ j ∈ active P l, mass P l j * g j) ≤ ∑ j ∈ P.image l, 2 * g j := by
    refine sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (hg j)
    unfold mass
    exact_mod_cast f.level j
  rw [group_levels, ← mul_sum] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg hs (fun j _ _ ↦ hg j)) (by norm_num))

end Frame

def priceAt (G : SimpleGraph V) (P : Finset V) (a b : V) (A C : ℝ) (i : V) :=
  if i ∈ special G P a b then C else A

def bill (G : SimpleGraph V) (P : Finset V) (l : V → ℤ) (a b : V) (A C : ℝ)
    (g : ℤ → ℝ) (i : V) := priceAt G P a b A C i * g (l i) / deg G (rest P) i

def edgeGain (G : SimpleGraph V) (P : Finset V) (v i : V) : ℝ :=
  2 * weight G univ v * weight G univ i - chargeAt G univ P i

def increase (G : SimpleGraph V) (P : Finset V) : ℝ :=
  2 * randic G univ - ((P.card:ℝ) - 1 + 2*√2-2)

namespace Frame
variable (f : Frame G P l a b)
include f

theorem columns (A C B M : ℝ) (g : ℤ → ℝ) (hA : 0 ≤ A) (hC : A ≤ C)
    (hg : ∀ i, 0 ≤ g i) (hM : ∀ i, g i ≤ M) (hB : (∑ i ∈ P, g (l i)) ≤ B) :
    (∑ v ∈ rest P, ∑ i ∈ nbr G P v, bill G P l a b A C g i) ≤ A*B + (C-A)*(2*M) := by
  rw [column G P (rest P)]
  apply le_trans (b := ∑ i ∈ P, priceAt G P a b A C i * g (l i))
  · refine sum_le_sum fun i _ ↦ ?_
    unfold bill
    rcases (deg_nonneg G (rest P) i).eq_or_lt with h|h
    · rw [← h,zero_mul]
      apply mul_nonneg _ (hg _)
      unfold priceAt
      split
      · exact hA.trans hC
      · exact hA
    · rw [mul_div_cancel₀ _ h.ne']
  let Q := P.filter (fun i ↦ i ∈ special G P a b)
  have hQ : Q.card = 2 := by
    obtain ⟨k,path⟩ := f.path
    rw [show Q = special G P a b by
      ext i
      exact mem_filter.trans (and_iff_right_of_imp (fun h ↦ Spine.special_sub h))]
    exact path.special_card
  have hQM : (∑ i ∈ Q, g (l i)) ≤ 2*M := by
    apply le_trans (sum_le_sum (s := Q) (f := fun i ↦ g (l i)) (fun _ _ ↦ hM _))
    rw [sum_const,nsmul_eq_mul,hQ,Nat.cast_ofNat]
  have he : (∑ i ∈ P, priceAt G P a b A C i * g (l i)) =
      A*(∑ i ∈ P, g (l i)) + (C-A)*(∑ i ∈ Q, g (l i)) := by
    unfold Q
    rw [sum_filter,mul_sum,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    unfold priceAt
    split <;> ring
  rw [he]
  exact add_le_add (mul_le_mul_of_nonneg_left hB hA)
    (mul_le_mul_of_nonneg_left hQM (sub_nonneg.mpr hC))

theorem balance :
    (∑ v ∈ rest P, (weight G univ v * row G (rest P) (weight G univ) v +
        ∑ i ∈ nbr G P v, edgeGain G P v i)) ≤ increase G P := by
  obtain ⟨k,path⟩ := f.path
  have h := split_lower G (subset_univ P) (fun _ hi ↦ path.path_deg hi)
  rw [path.path_form] at h
  exact le_sub_iff_add_le'.mpr h

end Frame
end
end RadiusGap
