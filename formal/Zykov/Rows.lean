import Zykov.Hall
import Zykov.Distribute

/-! The two-row host. The first row (inl) is reserved for the induced copy.
Only edges between different columns, meeting the second row, are optional. -/

namespace Zykov
open Finset Sum
variable {I : Type*} [Fintype I] [DecidableEq I]

def xs (S : Finset (I ⊕ I)) := univ.filter fun i => inl i ∈ S
def ys (S : Finset (I ⊕ I)) := univ.filter fun i => inr i ∈ S

@[simp] lemma mem_xs {S : Finset (I ⊕ I)} {i : I} : i ∈ xs S ↔ inl i ∈ S := by
  simp [xs]
@[simp] lemma mem_ys {S : Finset (I ⊕ I)} {i : I} : i ∈ ys S ↔ inr i ∈ S := by
  simp [ys]

lemma split_rows (S : Finset (I ⊕ I)) (g : I ⊕ I → ℤ) :
    ∑ i ∈ S, g i = (∑ i ∈ xs S, g (inl i)) + ∑ i ∈ ys S, g (inr i) := by
  have he : (∑ i, if i ∈ S then g i else 0) = ∑ i ∈ S, g i := by
    rw [sum_ite_mem,univ_inter]
  rw [← he,Fintype.sum_sum_type]
  simp [xs,ys,sum_filter]

def col : I ⊕ I → I := Sum.elim id id
def lower : I ⊕ I → Prop := Sum.elim (fun _ => False) (fun _ => True)

def weight (x y : I → ℤ) : I ⊕ I → ℤ := Sum.elim x y

def cap (x y : I → ℤ) : Mat (I ⊕ I)
  | inl _, inl _ => 0
  | inl i, inr j => if i = j then 0 else x i * y j
  | inr i, inl j => if i = j then 0 else y i * x j
  | inr i, inr j => if i = j then 0 else y i * y j

def want (x y : I → ℤ) (d : ℤ) (u : I ⊕ I) :=
  weight x y u * (d + 1 - (x (col u) + y (col u)))

def dense (x y : I → ℤ) (s : ℤ) : I ⊕ I → ℤ :=
  Sum.elim (fun i => x i * (x i - 1)) (fun i => y i * (s - 1))

variable {x y : I → ℤ} {s t : ℤ}

omit [Fintype I] in
lemma host_sym (x y : I → ℤ) : sym (cap x y) := by
  rintro (i|i) (j|j) <;> simp [cap,eq_comm,mul_comm]

omit [Fintype I] in
lemma host_diag (x y : I → ℤ) : hollow (cap x y) := by
  rintro (i|i) <;> simp [cap]

omit [Fintype I] in
lemma host_nn (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) : nonnegative (cap x y) := by
  rintro (i|i) (j|j)
  · exact le_rfl
  all_goals simp only [cap]; split
  all_goals
    first
    | exact le_rfl
    | exact mul_nonneg (hx _).le (hy _).le
    | exact mul_nonneg (hy _).le (hx _).le
    | exact mul_nonneg (hy _).le (hy _).le

omit [Fintype I] in
lemma host_cover (x : I → ℤ) (hy : ∀ i, 0 < y i) : Cover (cap x y) lower := by
  constructor
  · rintro (i|i) (j|j) <;> simp [cap,lower]
  · rintro (i|i) (j|j) <;> simp [lower]
    intro ne
    simp [cap,ne,mul_pos (hy i) (hy j)]

omit [Fintype I] in
lemma off_diag_sum (p : ℤ) (f : I → ℤ) (i : I) (S : Finset I) :
    (∑ j ∈ S, if i = j then 0 else p * f j) =
      p * ((∑ j ∈ S, f j) - if i ∈ S then f i else 0) := by
  have e : ∀ j, (if i = j then 0 else p * f j) =
      p * (f j - if i = j then f j else 0) := by
    intro j
    split <;> simp
  simp only [e, ← Finset.mul_sum,sum_sub_distrib,sum_ite_eq]

lemma row_X (ty : ∑ i, y i = t) (x : I → ℤ) (i : I) :
    row (cap x y) (inl i) = x i * (t - y i) := by
  rw [row,Fintype.sum_sum_type]
  simp only [cap,off_diag_sum,ty,mem_univ,if_true,sum_const_zero,zero_add]

lemma row_Y (sx : ∑ i, x i = s) (ty : ∑ i, y i = t) (i : I) :
    row (cap x y) (inr i) = y i * (s + t - (x i + y i)) := by
  rw [row,Fintype.sum_sum_type]
  simp only [cap,off_diag_sum,sx,ty,mem_univ,if_true]
  ring

lemma dense_complement (sx : ∑ i, x i = s) (ty : ∑ i, y i = t)
    (hc : cuts (cap x y) (dense x y s) (dense x y s)) :
    cuts (cap x y) (want x y t) (want x y t) := by
  have he : (fun i => row (cap x y) i - dense x y s i) = want x y t := by
    funext i
    cases i with
    | inl i =>
      rw [row_X ty]
      simp [dense,want,weight,col]
      ring
    | inr i =>
      rw [row_Y sx ty]
      simp [dense,want,weight,col]
      ring
  rw [← he]
  exact hc.complement (host_sym x y)

theorem between_degrees {p d q : ℤ}
    (hp : cuts (cap x y) (want x y p) (want x y p))
    (hq : cuts (cap x y) (want x y q) (want x y q))
    (lo : p ≤ d) (hi : d ≤ q) : cuts (cap x y) (want x y d) (want x y d) := by
  by_cases h : d = q
  · rwa [h]
  apply hp.interpolate hq (x := q - d) (y := d - p) (by omega) (by omega) (by omega)
  intro i
  unfold want
  ring

end Zykov
