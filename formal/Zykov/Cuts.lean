import Zykov.Factor

/-! One-set cut criterion, complementation and interpolation. -/

namespace Zykov
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {C : Mat V} {b : V → ℤ}

omit [Fintype V] [DecidableEq V] in
lemma box_flip (cs : sym C) (S T : Finset V) : box C S T = box C T S := by
  unfold box
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => cs j i

lemma box_compl (C : Mat V) (S T : Finset V) :
    box C S T + box C S Tᶜ = ∑ i ∈ S, row C i := by
  simp only [box,row,← sum_add_distrib,sum_add_sum_compl]

lemma reduce_box (cn : nonnegative C) (cs : sym C) (S T : Finset V) :
    box C (S \ T) (T \ S)ᶜ ≤ box C S Tᶜ := by
  have h₁ : box C (S ∩ T) Tᶜ + box C (S \ T) Tᶜ = box C S Tᶜ :=
    sum_inter_add_sum_sdiff S T _
  have h₂ : box C (S \ T) (T \ S)ᶜ =
      box C (S \ T) (S ∩ T) + box C (S \ T) Tᶜ := by
    have eq : (T \ S)ᶜ = (S ∩ T) ∪ Tᶜ := by ext i; simp; tauto
    have dj : Disjoint (S ∩ T) Tᶜ := disjoint_left.mpr fun i hi hi' =>
      mem_compl.mp hi' (mem_inter.mp hi).2
    simp only [eq,box,sum_union dj,sum_add_distrib]
  have h₃ : box C (S ∩ T) (S \ T) ≤ box C (S ∩ T) Tᶜ := by
    refine sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => cn i j)
    exact fun j hj => mem_compl.mpr (mem_sdiff.mp hj).2
  rw [h₂,box_flip cs (S \ T) (S ∩ T)]
  omega

def into (C : Mat V) (S : Finset V) (i : V) := ∑ j ∈ S, C i j

def pay (C : Mat V) (b : V → ℤ) (S : Finset V) (i : V) :=
  if i ∈ S then into C S i else min (b i) (into C S i)

def covered (C : Mat V) (b : V → ℤ) (S : Finset V) :=
  (∑ i ∈ S, b i) ≤ ∑ i, pay C b S i

/-- Supply the internal capacities in full. Outside the set each vertex can
contribute at most its demand or its capacity into the set. -/
theorem cuts_of_covered (cn : nonnegative C) (cs : sym C) (h : ∀ S, covered C b S) :
    cuts C b b := by
  have aux : ∀ S T : Finset V, Disjoint S T →
      (∑ i ∈ S, b i) - (∑ i ∈ T, b i) ≤ box C S Tᶜ := by
    intro S T disj
    have lhs := h S
    unfold covered at lhs
    rw [← sum_add_sum_compl T] at lhs
    have x : (∑ i ∈ T, pay C b S i) ≤ ∑ i ∈ T, b i := by
      refine sum_le_sum fun i hi => ?_
      simp [pay,show i ∉ S from fun h' => disjoint_left.mp disj h' hi]
    have y : (∑ i ∈ Tᶜ, pay C b S i) ≤ box C S Tᶜ := by
      rw [box_flip cs]
      refine sum_le_sum fun i _ => ?_
      change pay C b S i ≤ into C S i
      unfold pay
      split <;> simp
    omega
  intro S T
  have d : Disjoint (S \ T) (T \ S) := disjoint_left.mpr fun i h₁ h₂ =>
    (mem_sdiff.mp h₁).2 (mem_sdiff.mp h₂).1
  have := (aux _ _ d).trans (reduce_box cn cs S T)
  have := sum_inter_add_sum_sdiff S T b
  have t := sum_inter_add_sum_sdiff T S b
  rw [inter_comm T S] at t
  omega

lemma cuts.complement (hc : cuts C b b) (cs : sym C) :
    cuts C (fun i => row C i - b i) (fun i => row C i - b i) := by
  intro S T
  have a := hc T S
  have l := box_compl C S T
  have r := box_compl C T S
  rw [box_flip cs T S] at r
  simp only [sum_sub_distrib]
  omega

lemma cuts.interpolate {p q r : V → ℤ}
    (hp : cuts C p p) (hq : cuts C q q) {x y : ℤ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hn : 0 < x + y)
    (eq : ∀ i, (x+y)*r i = x*p i + y*q i) : cuts C r r := by
  intro S T
  apply le_of_mul_le_mul_left _ hn
  have he : ∀ S : Finset V, (x+y)*(∑ i ∈ S, r i) =
      x*(∑ i ∈ S, p i) + y*(∑ i ∈ S, q i) := by
    intro S
    simp only [Finset.mul_sum,eq,sum_add_distrib]
  rw [mul_sub,he,he]
  linarith only [mul_le_mul_of_nonneg_left (hp S T) hx,mul_le_mul_of_nonneg_left (hq S T) hy]

/-- A factor after multiplying every capacity and demand by the same positive
integer certifies all unscaled cuts. -/
lemma cuts.of_scaled {m : ℤ} (hm : 0 < m) {A : Mat V}
    (h : Factor (fun i j => m * C i j) (fun i => m * b i) A) : cuts C b b := by
  intro S T
  have a : box A S T + box A S Tᶜ = m * ∑ i ∈ S, b i := by
    rw [box_compl]
    simp only [h.deg,Finset.mul_sum]
  have e : box A S T + box A T Sᶜ = m * ∑ i ∈ T, b i := by
    rw [box_flip h.flip S T,box_compl]
    simp only [h.deg,Finset.mul_sum]
  have z := box_nonneg (A := A) (fun i j => (h.cap i j).1) T Sᶜ
  have x : box A S Tᶜ ≤ m * box C S Tᶜ := by
    simp only [box,Finset.mul_sum]
    exact sum_le_sum fun i _ => sum_le_sum fun j _ => (h.cap i j).2
  apply le_of_mul_le_mul_left _ hm
  rw [mul_sub]
  omega

end Zykov
