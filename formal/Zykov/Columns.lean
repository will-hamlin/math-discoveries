import Zykov.Problem
import Zykov.Low
import Zykov.Dense

/-! Construct the graph by filling every column and realizing only the
residual degrees on the two-row host. -/

namespace Zykov
open Finset Sum
variable {I V : Type*} [Fintype I] [Fintype V] [DecidableEq I]
variable {x y : I → ℤ} {s t d : ℤ}

def column (f : V → I ⊕ I) (v : V) := col (f v)

omit [Fintype I] in
lemma column_size {f : V → I ⊕ I} (hf : ∀ i, size f i = weight x y i) (i : I) :
    size (column f) i = x i + y i := by
  classical
  have eq : cell (column f) i = cell f (inl i) ∪ cell f (inr i) := by
    ext v
    simp only [mem_cell,column,mem_union]
    cases f v <;> simp [col]
  have dj : Disjoint (cell f (inl i)) (cell f (inr i)) := by
    refine disjoint_left.mpr fun v hv hv' => ?_
    have h := (mem_cell.mp hv).symm.trans (mem_cell.mp hv')
    contradiction
  have a := hf (inl i)
  have b := hf (inr i)
  unfold size at *
  rw [eq,card_union_of_disjoint dj,Nat.cast_add,a,b]
  rfl

lemma column_parity [DecidableEq V] {f : V → I ⊕ I}
    (hf : ∀ i, size f i = weight x y i)
    (par : ((Fintype.card V : ℤ) * d) % 2 = 0) :
    (∑ i, want x y d i) % 2 = 0 := by
  let C := cliques (column f)
  have he : (∑ i, want x y d i) = ∑ v, (d - row C v) := by
    rw [← by_cells f]
    refine sum_congr rfl fun i _ => ?_
    have e : (∑ v ∈ cell f i, (d - row C v)) =
        ∑ _ ∈ cell f i, (d+1-(x (col i) + y (col i))) := by
      refine sum_congr rfl fun v hv => ?_
      unfold C
      rw [cliques_row,column_size hf,column,mem_cell.mp hv]
      ring
    rw [e,sum_const,nsmul_eq_mul]
    change _ = size f i * _
    rw [hf]
    rfl
  have even : total C % 2 = 0 :=
    handshake (cliques_mask (column f)).flip (cliques_mask (column f)).diag
  rw [he,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
  unfold total at even
  omega

lemma column_quota {M : Mat (I ⊕ I)} {f : V → I ⊕ I}
    (h : Layout x y s t) (hf : ∀ i, size f i = weight x y i)
    (hm : Factor (cap x y) (want x y d) M) : Quota f M := by
  refine ⟨hm.flip,hm.diag,fun i j => ⟨(hm.cap i j).1, (hm.cap i j).2.trans ?_⟩⟩
  rw [hf,hf]
  have hp : ∀ i, 0 < weight x y i := by rintro (u|u); exact h.xp _; exact h.yp _
  have nn := mul_nonneg (hp i).le (hp j).le
  cases i <;> cases j <;> simp only [cap,weight,Sum.elim_inl,Sum.elim_inr] at *
  · exact nn
  all_goals split <;> first | exact nn | exact le_rfl

lemma column_graph {f : V → I ⊕ I} (h : Layout x y s t)
    (hf : ∀ i, size f i = weight x y i) {B : Mat V} (hb : Mask B)
    (zero : ∀ u v, cap x y (f u) (f v) = 0 → B u v = 0)
    (deg : ∀ u, row B u = d+1-(x (column f u) + y (column f u))) :
    realizes V I d s := by
  classical
  have miss : ∀ u v, column f u = column f v → B u v = 0 := by
    intro u v e
    apply zero
    unfold column at e
    cases hu : f u <;> cases hv : f v <;> simp [hu,hv,col] at e <;> simp [cap,e]
  obtain ⟨mask,filled⟩ := cliques_fill hb _ miss
  refine ⟨_,fun i => cell f (inl i),mask,?_,bound_of_columns _ filled,?_⟩
  · intro u
    have eq : row (fun v w => B v w + cliques (column f) v w) u =
        row B u + row (cliques (column f)) u := by simp [row,sum_add_distrib]
    rw [eq,cliques_row,column_size hf,deg]
    ring
  · have sz : ∀ i, ((cell f (inl i)).card : ℤ) = x i := fun i => hf (inl i)
    constructor
    · intro i
      apply card_pos.mp
      have := sz i
      have := h.xp i
      omega
    · intro i j ne
      refine disjoint_left.mpr fun v hv hv' => ?_
      exact ne (Sum.inl.inj ((mem_cell.mp hv).symm.trans (mem_cell.mp hv')))
    · simp only [sz,h.sx]
    · intro i j
      simp only [sz]
      exact h.bx i j
    · intro i j u hu v hv ne
      have a := mem_cell.mp hu
      have b := mem_cell.mp hv
      have z := zero u v (by rw [a,b]; rfl)
      simp [z,cliques,column,a,b,col,unitAt,Ne.symm ne,eq_comm]

lemma from_cuts (V : Type*) [Fintype V] (h : Layout x y s t)
    (n : (Fintype.card V : ℤ) = s+t) (par : ((Fintype.card V : ℤ)*d) % 2 = 0)
    (hc : cuts (cap x y) (want x y d) (want x y d)) :
    realizes V I d s := by
  classical
  have hp : ∀ i, 0 ≤ weight x y i := by
    rintro (i|i)
    · exact (h.xp _).le
    · exact (h.yp _).le
  obtain ⟨f,hf⟩ := partition V hp (by rw [Fintype.sum_sum_type]; exact (congrArg₂ (· + ·) h.sx h.ty).trans n.symm)
  obtain ⟨M,hm⟩ := integral_factor (host_nn h.xp h.yp) (host_sym x y) (host_diag x y)
    (host_cover x h.yp) hc (column_parity hf par)
  have e : ∀ i, row M i = size f i * (d+1-(x (col i) + y (col i))) :=
    fun i => by rw [hf,hm.deg]; rfl
  obtain ⟨B,hb,he,deg⟩ := distribute (column_quota h hf hm)
    (d := fun i => d+1-(x (col i) + y (col i))) e
  refine column_graph h hf hb ?_ deg
  intro u v zero
  have m := hm.cap (f u) (f v)
  rw [zero] at m
  exact block_extreme hb (f := f) (Or.inl rfl) (by rw [he,mul_zero]; omega) rfl rfl

/-- All normalized triples with at least three parts except the case
one vertex short of the covering bound. -/
theorem columns (V I : Type*) [Fintype V] [Fintype I] {s t d : ℤ}
    (n : (Fintype.card V : ℤ) = s+t)
    (many : 3 ≤ (Fintype.card I : ℤ)) (le : (Fintype.card I : ℤ) ≤ s)
    (st : s ≤ t) (hi : d ≤ t) (near : d < t → t ≤ s+1)
    (par : ((Fintype.card V : ℤ)*d) % 2 = 0)
    (enough : s+t ≤ (Fintype.card I : ℤ)*(d+1))
    (exclude : s+t ≠ (Fintype.card I : ℤ)*(d+1)-1) :
    realizes V I d s := by
  classical
  obtain ⟨x,y,h⟩ := layout_exists I many le st
  apply from_cuts V h n par
  by_cases e : d = t
  · rw [e]
    exact dense_endpoint h
  obtain ⟨p,pl,pc⟩ := low_endpoint h (near (by omega)) enough exclude
  exact between_degrees pc (dense_endpoint h) pl hi

end Zykov
