import Zykov.Allocate

/-! Realize block counts with the same degree at every vertex of a block
whenever the block average is an integer. -/

namespace Zykov
open Finset
variable {V I : Type*} [Fintype V] [DecidableEq I]

def cost (A : Mat V) := ∑ i, row A i ^ 2

private lemma cost_decreases [DecidableEq V] {A B : Mat V} {u v : V}
    (gap : row A v + 1 < row A u)
    (eq : ∀ i, row B i = row A i - unitAt u i + unitAt v i) : cost B < cost A := by
  have ne : u ≠ v := by intro e; subst u; omega
  have delta : ∀ i, row B i ^ 2 = row A i ^ 2 + unitAt u i * (1 - 2 * row A u)
      + unitAt v i * (1 + 2 * row A v) := by
    intro i
    rw [eq]
    by_cases h : i = u
    · subst i
      simp [unitAt,ne]
      ring
    by_cases g : i = v
    · subst i
      simp [unitAt,Ne.symm ne]
      ring
    simp [unitAt,h,g]
  simp only [cost,delta,sum_add_distrib,← Finset.sum_mul,sum_unitAt]
  omega

lemma shift {A : Mat V} {f : V → I} (ha : Mask A) (hd : hollow (blocks f A))
    {u v : V} (he : f u = f v) (gap : row A v + 1 < row A u) :
    ∃ B, Mask B ∧ blocks f B = blocks f A ∧ cost B < cost A := by
  classical
  have ne : v ≠ u := by intro e; subst u; omega
  obtain ⟨w,_,hw⟩ := exists_lt_of_sum_lt (show row A v < row A u by omega)
  have p := ha.bit v w
  have q := ha.bit u w
  have h1 : A u w = 1 := by omega
  have h0 : A v w = 0 := by omega
  have nvw : v ≠ w := by
    intro h
    subst w
    have hv := block_extreme ha (f := f) (Or.inl (rfl : (0 : ℤ) = 0))
      (by rw [hd,mul_zero]) he rfl
    omega
  obtain ⟨hm,le⟩ := single_edge ha h1
  let B := minus A (edge u w)
  have hb : Mask B := remove ha hm le
  have hz : B v w = 0 := by
    simp [B,minus,h0,edge,arc,unitAt,ne,nvw]
  refine ⟨_,add_edge hb nvw hz,?_,cost_decreases gap ?_⟩
  · unfold B
    rw [block_add,block_sub,block_edge,block_edge,he]
    funext i j
    simp [minus]
  · intro i
    have e : row (fun x y => B x y + edge v w x y) i =
        row B i + row (edge v w) i := by simp [row,sum_add_distrib]
    rw [e]
    unfold B
    rw [row_minus,row_edge,row_edge]
    ring

omit [Fintype V] in
private lemma bad_average {s : Finset V} {g : V → ℤ} {d : ℤ}
    (eq : ∑ i ∈ s, g i = ∑ _ ∈ s, d) {a : V} (ha : a ∈ s) (hne : g a ≠ d) :
    ∃ u ∈ s, ∃ v ∈ s, g v + 1 < g u := by
  by_cases h : g a < d
  · by_contra hc
    have he : ∀ i ∈ s, g i ≤ d := by
      intro i hi
      have : ¬ g a + 1 < g i := fun e => hc ⟨i,hi,a,ha,e⟩
      omega
    exact (sum_lt_sum he ⟨a,ha,h⟩).ne eq
  · by_contra hc
    have he : ∀ i ∈ s, d ≤ g i := by
      intro i hi
      have : ¬ g i + 1 < g a := fun e => hc ⟨a,ha,i,hi,e⟩
      omega
    exact (sum_lt_sum he ⟨a,ha,by omega⟩).ne eq.symm

/-- Integer counts with integral block averages lift to a simple graph. -/
theorem distribute [Fintype I] {f : V → I} {M : Mat I} (h : Quota f M) {d : I → ℤ}
    (deg : ∀ i, row M i = size f i * d i) :
    ∃ A : Mat V, Mask A ∧ blocks f A = M ∧ ∀ v, row A v = d (f v) := by
  obtain ⟨A,⟨ha,he⟩,hm⟩ := minimizing (fun A => Mask A ∧ blocks f A = M) cost
    (fun A _ => sum_nonneg fun v _ => sq_nonneg (row A v)) (allocate h)
  refine ⟨A,ha,he,fun x => ?_⟩
  by_contra hc
  have eq : ∑ v ∈ cell f (f x), row A v = ∑ _ ∈ cell f (f x), d (f x) := by
    rw [← row_blocks,he,deg]
    simp [size]
  obtain ⟨u,hu,v,hv,gap⟩ := bad_average eq (mem_cell.mpr rfl) hc
  obtain ⟨B,hb,e,lt⟩ := shift ha (f := f) (he.symm ▸ h.diag)
    ((mem_cell.mp hu).trans (mem_cell.mp hv).symm) gap
  exact lt.not_ge (hm B ⟨hb,e.trans he⟩)

end Zykov
