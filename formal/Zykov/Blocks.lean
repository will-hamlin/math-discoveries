import Zykov.Factor

/-! Moving between edge counts on cells and simple graphs. -/

namespace Zykov
open Finset
variable {V I : Type*} [Fintype V] [DecidableEq I]

def cell (f : V → I) (i : I) := univ.filter fun v => f v = i
def size (f : V → I) (i : I) : ℤ := (cell f i).card
def blocks (f : V → I) (A : Mat V) : Mat I :=
  fun i j => box A (cell f i) (cell f j)

@[simp] lemma mem_cell {f : V → I} {i : I} {x : V} : x ∈ cell f i ↔ f x = i := by
  simp [cell]

lemma by_cells [Fintype I] (f : V → I) (g : V → ℤ) :
    ∑ i, ∑ v ∈ cell f i, g v = ∑ v, g v := sum_fiberwise _ _ _

lemma size_sum [Fintype I] (f : V → I) :
    ∑ i, size f i = (Fintype.card V : ℤ) := by
  simpa [size] using by_cells f (fun _ => 1)

lemma cell_mul (f : V → I) (i : I) (d : I → ℤ) :
    ∑ v ∈ cell f i, d (f v) = size f i * d i := by
  calc
    _ = ∑ _ ∈ cell f i, d i := sum_congr rfl fun v hv => by rw [mem_cell.mp hv]
    _ = _ := by simp [size]

lemma row_blocks [Fintype I] (f : V → I) (A : Mat V) (i : I) :
    row (blocks f A) i = ∑ v ∈ cell f i, row A v := by
  unfold row blocks box
  rw [sum_comm]
  exact sum_congr rfl fun v _ => by_cells f (A v)

lemma block_add (f : V → I) (A B : Mat V) :
    blocks f (fun i j => A i j + B i j) = fun i j => blocks f A i j + blocks f B i j := by
  funext i j
  simp [blocks,box,sum_add_distrib]

lemma block_sub (f : V → I) (A B : Mat V) :
    blocks f (minus A B) = minus (blocks f A) (blocks f B) := by
  funext i j
  exact box_sub _ _ _ _

variable [DecidableEq V]

lemma block_edge (f : V → I) (u v : V) : blocks f (edge u v) = edge (f u) (f v) := by
  change blocks f (fun i j => arc u v i j + arc v u i j) = _
  rw [block_add]
  funext i j
  simp [blocks,box_arc,edge,arc,unitAt,eq_comm]

omit [Fintype V] in
lemma edge_eq {u v : V} (h : u ≠ v) (x y : V) :
    edge u v x y = if (x = u ∧ y = v) ∨ (x = v ∧ y = u) then 1 else 0 := by
  unfold edge arc unitAt
  split_ifs <;> grind

omit [Fintype V] in
lemma edge_sym (u v : V) : sym (edge u v) := by
  intro i j
  unfold edge arc
  ring

omit [Fintype V] in
lemma edge_diag {u v : V} (h : u ≠ v) : hollow (edge u v) := by
  intro i
  rw [edge_eq h]
  split <;> grind

omit [Fintype V] in
lemma add_edge {A : Mat V} (ha : Mask A) {u v : V} (ne : u ≠ v) (z : A u v = 0) :
    Mask (fun x y => A x y + edge u v x y) := by
  refine ⟨fun i j => by rw [ha.flip i j, edge_sym u v i j],
    fun i => by simp [ha.diag i,edge_diag ne i], ?_⟩
  intro i j
  rw [edge_eq ne]
  have := ha.bit i j
  have := ha.flip v u
  split <;> grind

omit [DecidableEq V] in
lemma block_extreme {A : Mat V} (ha : Mask A) {f : V → I} {i j : I}
    {a : ℤ} (ha' : a = 0 ∨ a = 1) (ht : blocks f A i j = size f i * size f j * a)
    {u v : V} (hu : f u = i) (hv : f v = j) : A u v = a := by
  let B := fun x y => A x y - a
  have he : box B (cell f i) (cell f j) = 0 := by
    unfold blocks size at ht
    simp only [B,box,sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_assoc]
    unfold box at ht
    exact sub_eq_zero.mpr ht
  have hx : u ∈ cell f i := mem_cell.mpr hu
  have hy : v ∈ cell f j := mem_cell.mpr hv
  rcases ha' with rfl|rfl
  · have hb : nonnegative B := fun x y => by simp [B,(ha.bit x y).1]
    exact sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg (fun y _ => hb u y)).mp
      ((sum_eq_zero_iff_of_nonneg (fun x _ => sum_nonneg fun y _ => hb x y)).mp he u hx) v hy)
  · have hb : ∀ x y, B x y ≤ 0 := fun x y => sub_nonpos.mpr (ha.bit x y).2
    exact sub_eq_zero.mp ((sum_eq_zero_iff_of_nonpos (fun y _ => hb u y)).mp
      ((sum_eq_zero_iff_of_nonpos (fun x _ => sum_nonpos fun y _ => hb x y)).mp he u hx) v hy)

end Zykov
