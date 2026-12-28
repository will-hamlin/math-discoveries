import Zykov.Blocks

/-! Choose arbitrary distinct pairs realizing the prescribed counts first. -/

namespace Zykov
open Finset
variable {V I : Type*} [Fintype V] [Fintype I] [DecidableEq I]

structure Quota (f : V → I) (M : Mat I) : Prop where
  flip : sym M
  diag : hollow M
  bound : ∀ i j, 0 ≤ M i j ∧ M i j ≤ size f i * size f j

variable {f : V → I} {M : Mat I}

omit [Fintype I] in
lemma Quota.decr (h : Quota f M) {i j : I} (hn : 0 < M i j) :
    Quota f (minus M (edge i j)) := by
  have ne : i ≠ j := by intro e; subst j; rw [h.diag] at hn; omega
  refine ⟨fun u v => by simp [minus,h.flip u v,edge_sym i j u v],
    fun u => by simp [minus,h.diag u,edge_diag ne u],?_⟩
  intro u v
  have := h.bound u v
  have := h.flip i j
  simp only [minus,edge_eq ne]
  split <;> grind

lemma Quota.decreases (h : Quota f M) {i j : I} (hn : 0 < M i j) :
    (total (minus M (edge i j))).toNat < (total M).toNat := by
  have ht : 0 ≤ total (minus M (edge i j)) :=
    sum_nonneg fun u _ => sum_nonneg fun v _ => ((h.decr hn).bound u v).1
  have eq : total (minus M (edge i j)) = total M - 2 := by
    unfold minus
    rw [total_sub]
    simp [total,sum_add_distrib]
  omega

omit [Fintype I] in
lemma vacancy {A : Mat V} (ha : Mask A) {i j : I}
    (hlt : blocks f A i j < size f i * size f j) :
    ∃ u v, f u = i ∧ f v = j ∧ A u v = 0 := by
  by_contra hc
  have heq : blocks f A i j = ∑ _ ∈ cell f i, ∑ _ ∈ cell f j, (1 : ℤ) := by
    refine sum_congr rfl fun u hu => sum_congr rfl fun v hv => ?_
    have := ha.bit u v
    have : A u v ≠ 0 := fun e => hc ⟨u,v,mem_cell.mp hu,mem_cell.mp hv,e⟩
    omega
  simp [size] at heq hlt
  omega

theorem allocate {M : Mat I} (h : Quota f M) : ∃ A : Mat V, Mask A ∧ blocks f A = M := by
  classical
  by_cases hp : ∃ i j, 0 < M i j
  · obtain ⟨i,j,hn⟩ := hp
    have ne : i ≠ j := by intro e; subst j; rw [h.diag] at hn; omega
    obtain ⟨A,ha,eq⟩ := allocate (h.decr hn)
    have lt : blocks f A i j < size f i * size f j := by
      rw [eq]
      have := h.bound i j
      simp [minus,edge_eq ne]
      omega
    obtain ⟨u,v,hu,hv,hz⟩ := vacancy ha lt
    have different : u ≠ v := by intro e; subst v; exact ne (hu.symm.trans hv)
    refine ⟨_,add_edge ha different hz,?_⟩
    rw [block_add,eq,block_edge,hu,hv]
    funext x y
    simp [minus]
  · refine ⟨fun _ _ => 0, ⟨fun _ _ => rfl, fun _ => rfl, fun _ _ => by simp⟩, ?_⟩
    funext i j
    have := h.bound i j
    have : ¬ 0 < M i j := fun e => hp ⟨i,j,e⟩
    simp [blocks,box,show M i j = 0 by omega]
termination_by (total M).toNat
decreasing_by exact h.decreases hn

end Zykov
