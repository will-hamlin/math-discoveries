import Zykov.Neighborhoods

/-! Remove the isolated clique components when one vertex is missing
from equality in the covering bound. -/

namespace Zykov
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {A : Mat V} {d : ℤ} {S K : Finset V} {w : V}

/-- A center whose closed neighborhood misses the overlap has no shared
vertex with any other center. -/
lemma exclusive (h : Mask A) (other : ∀ v, v ≠ w → (S ∩ closed A v).card = 1)
    {k : V} (hk : k ∈ S \ closed A w) :
    closed A k ⊆ avoid A (S.erase k) := by
  intro v hv
  have ne : v ≠ w := by
    intro e; subst v
    exact (mem_sdiff.mp hk).2 ((closed_flip h).mp hv)
  refine mem_avoid.mpr fun j hj hvj => ?_
  have eq : j = k :=
    card_le_one.mp (other v ne).le _ (mem_inter.mpr ⟨(mem_erase.mp hj).2,hvj⟩)
      _ (mem_inter.mpr ⟨(mem_sdiff.mp hk).1,(closed_flip h).mp hv⟩)
  exact (mem_erase.mp hj).1 eq

lemma Largest.is_clique (l : Largest A S) (h : Mask A) {k : V} (hk : k ∈ S)
    (only : closed A k ⊆ avoid A (S.erase k)) {x : V} (hx : x ∈ closed A k) :
    closed A k ⊆ closed A x := by
  intro y hy
  by_contra hn
  have yx : y ≠ x := fun e => hn (mem_closed.mpr (Or.inl e))
  have xy : A x y = 0 := by
    have ne : A x y ≠ 1 := fun e => hn (mem_closed.mpr (Or.inr e))
    have := h.bit x y
    omega
  have sub : ({x,y} : Finset V) ⊆ avoid A (S.erase k) := by
    intro v hv
    rcases mem_insert.mp hv with rfl|hv
    · exact only hx
    rw [mem_singleton.mp hv]
    exact only hy
  have hi : independent A {x,y} := by simp [independent,h.diag x,h.diag y,h.flip y x,xy]
  have le := l.room h (erase_subset k S) sub hi
  rw [card_erase_of_mem hk,card_pair (Ne.symm yx)] at le
  omega

lemma Largest.regular_remainder (l : Largest A S) (h : Mask A) (r : regular A d)
    (other : ∀ v, v ≠ w → (S ∩ closed A v).card = 1) :
    restricted A (avoid A (S \ closed A w)) d := by
  intro u hu
  rw [← r u]
  refine sum_filter_of_ne fun v _ edge => ?_
  by_contra bad
  obtain ⟨k,hk⟩ := nonempty_iff_ne_empty.mpr bad
  obtain ⟨ks,kv⟩ := mem_inter.mp hk
  have vk := (closed_flip h).mp kv
  have sub := l.is_clique h (mem_sdiff.mp ks).1 (exclusive h other ks) vk
  have eq : closed A k = closed A v := eq_of_subset_of_card_le sub
    (by have := closed_card h r k; have := closed_card h r v; omega)
  have uv : u ∈ closed A v := mem_closed.mpr (Or.inr (by rw [h.flip]; have := h.bit u v; omega))
  rw [← eq] at uv
  exact mem_avoid.mp hu k ks ((closed_flip h).mp uv)

lemma remainder_size (h : Mask A) (r : regular A d)
    (order : (Fintype.card V : ℤ) = (S.card : ℤ)*(d+1)-1)
    (twice : (S ∩ closed A w).card = 2)
    (other : ∀ v, v ≠ w → (S ∩ closed A v).card = 1) :
    ((avoid A (S \ closed A w)).card : ℤ) = 2*d+1 := by
  let K := S \ closed A w
  have le : ∀ v, (K ∩ closed A v).card ≤ 1 := by
    intro v
    by_cases eq : v = w
    · subst v
      have z : K ∩ closed A w = ∅ := by ext u; simp [K]
      simp [z]
    · rw [← other v eq]
      exact card_le_card (inter_subset_inter_right (show K ⊆ S from sdiff_subset))
  have unit : ∀ v, ((K ∩ closed A v).card : ℤ) + (if K ∩ closed A v = ∅ then 1 else 0) = 1 := by
    intro v
    split
    · rename_i eq
      simp [eq]
    · rename_i ne
      have := card_pos.mpr (nonempty_iff_ne_empty.mpr ne)
      have := le v
      omega
  have sum := sum_congr (s₁ := (univ : Finset V)) rfl (fun v _ => unit v)
  rw [sum_add_distrib,cover_count h r,sum_boole,sum_const,card_univ,nsmul_eq_mul,mul_one] at sum
  have cards : (K.card : ℤ)+2 = S.card := by
    have := card_sdiff_add_card_inter S (closed A w)
    unfold K
    omega
  change ((avoid A K).card : ℤ) = _
  unfold avoid
  rw [← cards] at order
  linarith only [sum,order]

lemma Largest.short_bound (l : Largest A S) (h : Mask A) (r : regular A d)
    (order : (Fintype.card V : ℤ) = (S.card : ℤ)*(d+1)-1) : d ≤ 2 := by
  obtain ⟨w,twice,other⟩ := l.one_extra h r order
  let K := S \ closed A w
  let W := avoid A K
  have size : (W.card : ℤ) = 2*d+1 := remainder_size h r order twice other
  have b : boundedOn A W 2 := by
    intro T ht it
    have hk : K ⊆ S := sdiff_subset
    have := l.room h hk ht it
    have eq : K.card + (S ∩ closed A w).card = S.card := card_sdiff_add_card_inter S _
    omega
  have reg : restricted A W d := l.regular_remainder h r other
  have odd : (W.card : ℤ) % 2 ≠ 0 := by omega
  have e := triangle_bound h.anti reg.anti (tri_of_bound h b) odd
  omega

end Zykov
