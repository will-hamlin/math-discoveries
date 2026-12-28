import Zykov.Trails

/-! Parity and support calculations for rounding half-integral matrices. -/

open Finset
namespace Zykov
variable {V : Type*} [Fintype V]

/-- Every symmetric loopless integer matrix has even total. -/
lemma handshake {A : Mat V} (hs : sym A) (hd : hollow A) : total A % 2 = 0 := by
  let f := Fintype.equivFin V
  let B : Mat V := fun i j => if f i < f j then A i j else 0
  have h : ∀ i j, A i j = B i j + B j i := by
    intro i j
    rcases lt_trichotomy (f i) (f j) with hij|hij|hij
    · simp [B,hij,not_lt.mpr hij.le]
    · have := f.injective hij
      subst j
      simp [B,hd i]
    · simp [B,hij,not_lt.mpr hij.le,hs i j]
  have eq : total A = total B + total B := by
    unfold total row
    calc
      _ = ∑ i, ∑ j, (B i j + B j i) :=
        sum_congr rfl fun i _ => sum_congr rfl fun j _ => h i j
      _ = _ := by simp only [sum_add_distrib]; rw [sum_comm (f := fun i j => B j i)]
  omega

def oddM (A : Mat V) : Mat V := fun i j => A i j % 2

omit [Fintype V] in
lemma odd_mask {A : Mat V} (hs : sym A) (hd : hollow A) : Mask (oddM A) := by
  refine ⟨fun i j => by simp [oddM,hs i j], fun i => by simp [oddM,hd i], ?_⟩
  intro i j
  unfold oddM
  omega

lemma row_par (A : Mat V) (i : V) : row (oddM A) i % 2 = row A i % 2 :=
  (sum_int_mod univ 2 (A i)).symm

def half (A : Mat V) : Mat V := fun i j => A i j / 2

lemma row_half {A : Mat V} (h : ∀ i j, oddM A i j = 0) (i : V) :
    row A i = 2 * row (half A) i := by
  rw [row, row, Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have := h i j
  unfold oddM at this
  unfold half
  omega

lemma four_dvd {A : Mat V} (hs : sym A) (hd : hollow A) (h : ∀ i j, oddM A i j = 0) :
    total A % 4 = 0 := by
  have e : total A = 2 * total (half A) := by
    simp only [total,row_half h,Finset.mul_sum]
  have := handshake (A := half A) (fun i j => by simp [half,hs i j])
    (fun i => by simp [half,hd i])
  omega

lemma Mask.row_nn {F : Mat V} (hf : Mask F) (i : V) : 0 ≤ row F i :=
  sum_nonneg fun j _ => hf.nonneg i j

lemma Mask.entry_le {F : Mat V} (hf : Mask F) (i j : V) : F i j ≤ row F i :=
  single_le_sum (fun k _ => hf.nonneg i k) (mem_univ j)

lemma Mask.row_le {F : Mat V} (hf : Mask F) (i : V) : row F i ≤ total F :=
  single_le_sum (fun k _ => hf.row_nn k) (mem_univ i)

omit [Fintype V] in
lemma Fits.delete {F D : Mat V} (d : Fits F D) (h : Mask F) :
    Mask (minus F (used D)) := remove h (mask_used h d) (used_le h d)

lemma rem_par {F D : Mat V} (h : Mask F) (d : Fits F D)
    (hF : ∀ i, row F i % 2 = 0) (hD : ∀ i, row D i % 2 = 0) (i : V) :
    row (minus F (used D)) i % 2 = 0 := by
  have eq : used D = oddM D := by
    funext u v
    have := h.bit u v
    have := d.bound u v
    unfold used oddM
    split <;> omega
  have e := row_par D i
  have := hF i
  have := hD i
  rw [row_minus,eq]
  omega

/-- Minimize a nonnegative integer statistic on a nonempty class. -/
lemma minimizing {X : Type*} (P : X → Prop) (cost : X → ℤ)
    (nn : ∀ x, P x → 0 ≤ cost x) (hex : ∃ x, P x) :
    ∃ x, P x ∧ ∀ y, P y → cost x ≤ cost y := by
  classical
  obtain ⟨x,hx⟩ := hex
  have h : ∃ n, ∃ y, P y ∧ (cost y).toNat = n := ⟨_,x,hx,rfl⟩
  obtain ⟨y,hy,eq⟩ := Nat.find_spec h
  refine ⟨y,hy,fun z hz => ?_⟩
  have := Nat.find_min' h ⟨z,hz,rfl⟩
  have := nn z hz
  omega

end Zykov
