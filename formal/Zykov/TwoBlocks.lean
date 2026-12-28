import Zykov.Five

/-! Lift a block scheme, then choose the two parts of the induced copy. -/

namespace Zykov
open Finset
variable {a b c d e v w r z k : ℤ}

theorem Scheme.build (h : Scheme a b c d e v w r z k) (V : Type*) [Fintype V]
    {s D : ℤ} (n : (Fintype.card V : ℤ) = a+b+c+d+e)
    (deg : (Fintype.card V : ℤ) - 1 - k = D)
    (lo : 2 ≤ s) (left : s/2 ≤ a) (right : s-s/2 ≤ b+e) :
    realizes V (Fin 2) D s := by
  classical
  let p := five a b c d e
  let M := bands (a*b) v w r z (a*e)
  have cnt : ∑ i, p i = (Fintype.card V : ℤ) := by rw [sum5]; exact n.symm
  obtain ⟨f,hf⟩ := partition V h.nn cnt
  have quota : Quota f M := by
    refine ⟨bands_sym _ _ _ _ _ _,bands_diag _ _ _ _ _ _,fun i j => ?_⟩
    rw [hf,hf]
    exact h.cap i j
  obtain ⟨B,hb,be,bd⟩ := distribute quota (d := fun _ => k)
    (fun i => by rw [hf]; exact h.degree i)
  have zero : ∀ u v, M (f u) (f v) = 0 → B u v = 0 := by
    intro u v hm
    exact block_extreme hb (f := f) (Or.inl rfl) (by rw [be,hm,mul_zero]) rfl rfl
  have pos : ∀ u v, B u v = 1 → M (f u) (f v) ≠ 0 := by
    intro u v eq hz
    have := zero u v hz
    omega
  have no : triangleFree B univ := by
    intro u _ v _ w _ uv uw vw
    exact bands_free h.alt _ _ _ (pos u v uv) (pos u w uw) (pos v w vw)
  have full : ∀ u v, M (f u) (f v) = p (f u) * p (f v) → B u v = 1 := by
    intro u v hm
    exact block_extreme hb (f := f) (Or.inr rfl)
      (by rw [be,hf,hf,mul_one]; exact hm) rfl rfl
  have dj : Disjoint (cell f 1) (cell f 4) := by
    refine disjoint_left.mpr fun x hx hx' => ?_
    have : (1 : Fin 5) = 4 := (mem_cell.mp hx).symm.trans (mem_cell.mp hx')
    contradiction
  have sz : ((cell f 1 ∪ cell f 4).card : ℤ) = b+e := by
    rw [card_union_of_disjoint dj,Nat.cast_add]
    exact congrArg₂ (· + ·) (hf 1) (hf 4)
  have sz0 : ((cell f 0).card : ℤ) = a := hf 0
  obtain ⟨P,sp,cp⟩ := take_subset (S := cell f 0) (k := s/2) (by omega) (by omega)
  obtain ⟨Q,sq,cq⟩ := take_subset (S := cell f 1 ∪ cell f 4)
    (k := s-s/2) (by omega) (by omega)
  have px : ∀ u ∈ P, f u = 0 := fun u hu => mem_cell.mp (sp hu)
  have qx : ∀ u ∈ Q, f u = 1 ∨ f u = 4 := fun u hu =>
    (mem_union.mp (sq hu)).imp mem_cell.mp mem_cell.mp
  have pd : Disjoint P Q := by
    refine disjoint_left.mpr fun u hu hu' => ?_
    have hq := qx u hu'
    rw [px u hu] at hq
    revert hq
    decide
  have pp : independent B P := by
    intro u hu v hv
    exact zero _ _ (by rw [px _ hu,px _ hv]; rfl)
  have qq : independent B Q := by
    intro u hu v hv
    apply zero
    rcases qx u hu with h₁|h₁ <;> rcases qx v hv with h₂|h₂ <;> rw [h₁,h₂] <;> rfl
  have pq : ∀ u ∈ P, ∀ v ∈ Q, B u v = 1 := by
    intro u hu v hv
    apply full
    rcases qx v hv with eq|eq <;> rw [px u hu,eq] <;> rfl
  have reg : regular B k := bd
  refine ⟨anti B,_,hb.anti,?_,?_,pair_copy (s := s) (by omega) (by omega) (by omega)
    (by omega) pd pp qq pq hb⟩
  · rw [← deg]
    exact reg.anti
  · simpa only [Fintype.card_fin] using bound_of_tri no

end Zykov
