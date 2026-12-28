import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.Interval

/-!
Layer and overlap estimates. Everything here only uses a finite set X of
objects, their integer levels and finite index sets. No graph is required.
-/
namespace DiameterGap
open Real Finset
open scoped Classical
noncomputable section

def Close (r i j : ℤ) : Prop := i-r ≤ j ∧ j ≤ i+r

theorem Close.symm {r i j : ℤ} (h : Close r i j) : Close r j i := by
  unfold Close at *
  omega

theorem Close.add {r t i j k : ℤ} (h : Close r i j) (h' : Close t j k) :
    Close (r+t) i k := by
  unfold Close at *
  omega

variable {V : Type*} (X : Finset V) (l : V → ℤ)

def active := X.image l
def mass (j : ℤ) : ℝ := (X.filter (fun v ↦ l v = j)).card
def pop (r i : ℤ) : ℝ := (X.filter (fun v ↦ Close r i (l v))).card
def radius (i : ℤ) : ℝ := √(2 + pop X l 2 i)
def total := ∑ j ∈ active X l, √(mass X l j)
def allowance (i : ℤ) :=
  ∑ j ∈ (active X l).filter (Close 3 i), √(mass X l j)

theorem allowance_nonneg (i : ℤ) : 0 ≤ allowance X l i :=
  sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _

theorem mass_nonneg (i : ℤ) : 0 ≤ mass X l i := by unfold mass; positivity
theorem pop_nonneg (r i : ℤ) : 0 ≤ pop X l r i := by unfold pop; positivity
theorem radius_pos (i : ℤ) : 0 < radius X l i :=
  Real.sqrt_pos.mpr (by linarith [pop_nonneg X l 2 i])
theorem total_nonneg : 0 ≤ total X l :=
  sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _

theorem occupied {j : ℤ} (hj : j ∈ active X l) : 1 ≤ mass X l j := by
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hj
  have h := card_pos.mpr (show (X.filter (fun u ↦ l u = l v)).Nonempty from
    ⟨v,mem_filter.mpr ⟨hv,rfl⟩⟩)
  unfold mass
  exact_mod_cast h

theorem pop_step {i j : ℤ} (r : ℤ) (h : Close 1 i j) :
    pop X l r j ≤ pop X l (1+r) i := by
  unfold pop
  exact_mod_cast card_le_card (show (X.filter fun v ↦ Close r j (l v)) ⊆
      X.filter (fun v ↦ Close (1+r) i (l v)) from fun v hv ↦ by
    obtain ⟨hx,hc⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨hx,h.add hc⟩)

theorem group_levels (f : ℤ → ℝ) :
    ∑ i ∈ active X l, mass X l i * f i = ∑ v ∈ X, f (l v) := by
  unfold mass
  simp_rw [← nsmul_eq_mul, ← sum_const, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun v hv ↦ ?_
  simp [active,mem_image_of_mem l hv]

theorem pop_sum (r i : ℤ) :
    pop X l r i = ∑ j ∈ (active X l).filter (Close r i), mass X l j := by
  have h := group_levels X l (fun j ↦ if Close r i j then 1 else 0)
  simp only [mul_ite,mul_one,mul_zero,← sum_filter,sum_const,nsmul_eq_mul] at h
  unfold pop
  simpa using h.symm

private theorem overlap {W : Type*} (I : Finset W) (J : Finset ℤ)
    (R : W → ℤ → Prop) (w : ℤ → ℝ) (k : ℕ) (hw : ∀ j, 0 ≤ w j)
    (hc : ∀ j ∈ J, (I.filter (fun i ↦ R i j)).card ≤ k) :
    (∑ i ∈ I, ∑ j ∈ J.filter (R i), w j) ≤ (k:ℝ) * ∑ j ∈ J, w j := by
  simp_rw [sum_filter]
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun j hj ↦ ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc j hj) (hw j)

private theorem sum_sqrt_sq (J : Finset ℤ) :
    (∑ i ∈ J, mass X l i) ≤ (∑ i ∈ J, √(mass X l i))^2 := by
  induction J using Finset.induction_on with
  | empty => simp
  | @insert i J hi ih =>
    rw [sum_insert hi, sum_insert hi]
    have h := sum_nonneg (s := J) (fun j _ ↦ Real.sqrt_nonneg (mass X l j))
    nlinarith only [ih,Real.sq_sqrt (mass_nonneg X l i),
                    mul_nonneg (Real.sqrt_nonneg (mass X l i)) h]

theorem allowance_sq (i : ℤ) : pop X l 3 i ≤ (allowance X l i)^2 := by
  rw [pop_sum]
  exact sum_sqrt_sq X l _

private def others (i j : ℤ) : Prop := Close 2 i j ∧ j ≠ i

theorem radius_sum : (∑ i ∈ active X l, radius X l i) ≤ (4+√3) * total X l := by
  let J := active X l
  let w := fun j ↦ √(mass X l j)
  have ho : (∑ i ∈ J, ∑ j ∈ J.filter (others i), w j) ≤ 4 * total X l := by
    have hc : ∀ j ∈ J, (J.filter fun i ↦ others i j).card ≤ 4 := by
      intro j _
      have hsub : (J.filter fun i ↦ others i j) ⊆ {j-2,j-1,j+1,j+2} := by
        intro i hi
        have h := (mem_filter.mp hi).2
        unfold others Close at h
        simp only [mem_insert,mem_singleton]
        omega
      have h := card_le_card hsub
      have h' : ({j-2,j-1,j+1,j+2} : Finset ℤ).card ≤ 4 := by
        exact (card_insert_le ..).trans (Nat.add_le_add_right ((card_insert_le ..).trans
          (Nat.add_le_add_right ((card_insert_le ..).trans
            (Nat.add_le_add_right (card_singleton _).le 1)) 1)) 1)
      exact h.trans h'
    simpa only [Nat.cast_ofNat,total] using overlap J J others w 4 (fun j ↦ Real.sqrt_nonneg _) hc
  have point : ∀ i ∈ J, radius X l i ≤ √3 * w i + ∑ j ∈ J.filter (others i), w j := by
    intro i hi
    have hsplit : J.filter (Close 2 i) = insert i (J.filter (others i)) := by
      ext j
      simp only [mem_filter,mem_insert,others]
      by_cases e : j=i
      · subst j; simp [hi,Close]
      · simp [e]
    have hnot : i ∉ J.filter (others i) := by simp [others]
    have hpop : pop X l 2 i = mass X l i + ∑ j ∈ J.filter (others i), mass X l j := by
      rw [pop_sum,hsplit,sum_insert hnot]
    have hn := sum_nonneg (s := J.filter (others i)) (fun j _ ↦ Real.sqrt_nonneg (mass X l j))
    have hm := mass_nonneg X l i
    have h3 : (√(3:ℝ) * w i)^2 = 3 * mass X l i := by
      unfold w
      rw [mul_pow,Real.sq_sqrt (by norm_num), Real.sq_sqrt hm]
    have hs := mul_nonneg (show 0 ≤ √3 * w i by unfold w; positivity) hn
    unfold radius
    apply Real.sqrt_le_iff.mpr
    refine ⟨add_nonneg (by unfold w; positivity) hn, ?_⟩
    rw [hpop]
    have hw := sum_sqrt_sq X l (J.filter (others i))
    change 0 ≤ √3 * w i * ∑ j ∈ J.filter (others i), w j at hs
    change (∑ j ∈ J.filter (others i), mass X l j) ≤ (∑ j ∈ J.filter (others i), w j)^2 at hw
    linarith only [h3,hs,hw,occupied X l hi]
  have hi := sum_le_sum point
  rw [sum_add_distrib,← mul_sum] at hi
  change (∑ i ∈ J, radius X l i) ≤ √3 * total X l + _ at hi
  change (∑ i ∈ J, radius X l i) ≤ _
  linarith only [ho,hi]

theorem reserve_sum (m : V → ℝ)
    (hm : ∀ v ∈ X, 0 < m v) (hbound : ∀ v ∈ X, m v ≤ radius X l (l v)) :
    total X l ≤ (4+√3) * ∑ v ∈ X, 1/m v := by
  let K : ℝ := 4 + √3
  have hK : 0 < K := by unfold K; positivity
  have hR : (∑ i ∈ active X l, mass X l i * (1/radius X l i)) ≤ ∑ v ∈ X, 1/m v := by
    rw [group_levels X l (fun j ↦ 1/radius X l j)]
    exact sum_le_sum fun v hv ↦ one_div_le_one_div_of_le (hm v hv) (hbound v hv)
  have point : ∀ i ∈ active X l, 2*K*√(mass X l i) ≤
      K^2*(mass X l i * (1/radius X l i)) + radius X l i := by
    intro i _
    have hp := radius_pos X l i
    apply le_of_mul_le_mul_right _ hp
    rw [add_mul,mul_assoc (K^2),mul_assoc (mass X l i), one_div_mul_cancel hp.ne',mul_one]
    have he : (K*√(mass X l i))^2 = K^2*mass X l i := by
      rw [mul_pow,Real.sq_sqrt (mass_nonneg X l i)]
    linarith only [sq_nonneg (K*√(mass X l i)-radius X l i),he]
  have h := sum_le_sum point
  rw [← mul_sum,sum_add_distrib,← mul_sum] at h
  change 2*K*total X l ≤ _ at h
  change total X l ≤ K * _
  apply le_of_mul_le_mul_left _ hK
  have h' : (∑ i ∈ active X l, radius X l i) ≤ K * total X l := radius_sum X l
  linarith only [h,h',mul_le_mul_of_nonneg_left hR (sq_nonneg K)]

theorem window_bound (P : Finset V) (B : V → ℝ)
    (hinj : Set.InjOn l P) (hb : ∀ v ∈ P, B v = 120 ∨ B v = 72)
    (hs : (P.filter (fun i ↦ B i=72)).card ≤ 2) :
    (∑ i ∈ P, (1 / B i)*allowance X l (l i)) ≤ 5/72 * total X l := by
  let R := fun i j ↦ Close 3 (l i) j
  let w := fun j ↦ √(mass X l j)
  have full : (∑ i ∈ P, allowance X l (l i)) ≤ 7 * total X l := by
    have hc : ∀ j ∈ active X l, (P.filter fun i ↦ R i j).card ≤ 7 := by
      intro j _
      let F := P.filter fun i ↦ R i j
      have hsub : F.image l ⊆ Finset.Icc (j-3) (j+3) := by
        intro k hk
        obtain ⟨v,hv,rfl⟩ := mem_image.mp hk
        have h := ((mem_filter.mp hv).2 : Close 3 (l v) j).symm
        exact mem_Icc.mpr h
      have hi : Set.InjOn l F := fun _ hx _ hy he ↦
        hinj (mem_filter.mp hx).1 (mem_filter.mp hy).1 he
      have h := card_le_card hsub
      rw [card_image_of_injOn hi, Int.card_Icc] at h
      change F.card ≤ 7
      omega
    simpa only [Nat.cast_ofNat,total,allowance] using
      overlap P (active X l) R w 7 (fun _ ↦ Real.sqrt_nonneg _) hc
  have extra : (∑ i ∈ P.filter (fun i ↦ B i=72), allowance X l (l i)) ≤ 2 * total X l := by
    let Q := P.filter (fun i ↦ B i=72)
    have hc : ∀ j ∈ active X l, (Q.filter fun i ↦ R i j).card ≤ 2 :=
      fun _ _ ↦ (card_filter_le ..).trans hs
    simpa only [Nat.cast_ofNat,total,allowance] using
      overlap Q (active X l) R w 2 (fun _ ↦ Real.sqrt_nonneg _) hc
  have he : (∑ i ∈ P, (1/B i)*allowance X l (l i)) =
      1/120 * (∑ i ∈ P, allowance X l (l i)) +
      1/180 * (∑ i ∈ P.filter (fun i ↦ B i=72), allowance X l (l i)) := by
    rw [sum_filter, mul_sum,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun i hi ↦ ?_
    rcases hb i hi with h|h
    · rw [h,if_neg (by norm_num)]; ring
    · rw [h,if_pos rfl]; ring
  rw [he]
  linarith only [full,extra]

#print axioms reserve_sum
#print axioms window_bound
end
end DiameterGap
