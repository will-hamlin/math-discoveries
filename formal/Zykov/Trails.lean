import Zykov.Basic

/-!
Alternating unit changes on edge sets of even degree.
The trail is represented by its signed incidence matrix.
-/

namespace Zykov
open Finset
variable {V : Type*}

structure Mask (F : Mat V) : Prop where
  flip : sym F
  diag : hollow F
  bit : ∀ i j, 0 ≤ F i j ∧ F i j ≤ 1

structure Fits (F D : Mat V) : Prop where
  flip : sym D
  bound : ∀ i j, -F i j ≤ D i j ∧ D i j ≤ F i j

def used (D : Mat V) : Mat V := fun i j => if D i j = 0 then 0 else 1
def minus (F D : Mat V) : Mat V := fun i j => F i j - D i j

lemma mask_used {F D : Mat V} (h : Mask F) (d : Fits F D) : Mask (used D) := by
  constructor
  · intro i j
    simp [used, d.flip i j]
  · intro i
    have hi := d.bound i i
    rw [h.diag i] at hi
    simp [used, show D i i = 0 by omega]
  · intro i j
    unfold used
    split <;> omega

lemma used_le {F D : Mat V} (h : Mask F) (d : Fits F D) (i j : V) : used D i j ≤ F i j := by
  have := h.bit i j
  have := d.bound i j
  unfold used
  split <;> omega

lemma remove {F E : Mat V} (hf : Mask F) (he : Mask E) (h : ∀ i j, E i j ≤ F i j) :
    Mask (minus F E) := by
  constructor
  · intro i j
    simp [minus,hf.flip i j,he.flip i j]
  · intro i
    simp [minus,hf.diag i,he.diag i]
  · intro i j
    have := hf.bit i j
    have := he.bit i j
    have := h i j
    unfold minus
    omega

lemma combine {F E D : Mat V} (hf : Mask F) (he : Mask E)
    (d : Fits (minus F E) D) :
    Fits F (minus E D) ∧ (∀ i j, used (minus E D) i j = E i j + used D i j) := by
  constructor
  · constructor
    · intro i j
      simp [minus,he.flip i j,d.flip i j]
    · intro i j
      have := d.bound i j
      have := he.bit i j
      unfold minus at *
      omega
  · intro i j
    have := hf.bit i j
    have := he.bit i j
    have := d.bound i j
    unfold used minus at *
    split <;> split <;> omega

variable [Fintype V]

lemma row_minus (F D : Mat V) (i : V) : row (minus F D) i = row F i - row D i := by
  simp [row,minus,sum_sub_distrib]

omit [Fintype V] in
lemma Mask.nonneg {F : Mat V} (h : Mask F) : nonnegative F := fun i j => (h.bit i j).1

lemma Mask.total_nonneg {F : Mat V} (h : Mask F) : 0 ≤ total F :=
  sum_nonneg fun i _ => sum_nonneg fun j _ => h.nonneg i j

lemma has_one {F : Mat V} (h : Mask F) {i : V} (hn : row F i ≠ 0) :
    ∃ j, F i j = 1 := by
  by_contra hc
  apply hn
  refine sum_eq_zero fun j _ => ?_
  have hx := h.bit i j
  have hy : F i j ≠ 1 := fun e => hc ⟨j,e⟩
  omega

variable [DecidableEq V]

omit [Fintype V] in
lemma single_edge {F : Mat V} (hf : Mask F) {i j : V} (hij : F i j = 1) :
    Mask (edge i j) ∧ (∀ u v, edge i j u v ≤ F u v) := by
  have ne : i ≠ j := by intro e; subst j; rw [hf.diag] at hij; contradiction
  have rev : j ≠ i := Ne.symm ne
  constructor
  · constructor
    · intro u v
      unfold edge arc
      ring
    · intro u
      by_cases h : u = i
      · subst u
        simp [edge,arc,unitAt,ne]
      · simp [edge,arc,unitAt,h]
    · intro u v
      by_cases h : u = i <;> by_cases k : v = i <;>
        by_cases p : u = j <;> by_cases q : v = j <;>
        simp [edge,arc,unitAt,h,k,p,q,ne,rev]
  · intro u v
    have nn := hf.nonneg u v
    have hji := (hf.flip j i).trans hij
    by_cases h : u = i <;> by_cases k : v = i <;>
      by_cases p : u = j <;> by_cases q : v = j <;>
      simp [edge,arc,unitAt,h,k,p,q,ne,rev,hij,hji] <;> grind

lemma smaller {F : Mat V} {s t : V} (hd : Mask (minus F (edge s t))) :
    (total (minus F (edge s t))).toNat < (total F).toNat := by
  have := hd.total_nonneg
  have eq : total (minus F (edge s t)) = total F - 2 := by
    unfold minus
    rw [total_sub]
    simp [total,sum_add_distrib]
  omega

lemma walk {F : Mat V} (hf : Mask F) (s t : V) (hne : s ≠ t)
    (par : ∀ i, (row F i - unitAt s i - unitAt t i) % 2 = 0) :
    ∃ (D : Mat V) (q : ℤ), Fits F D ∧ row (used D) s = 1 ∧
      (q = 1 ∨ q = -1) ∧ ∀ i, row D i = unitAt t i + q * unitAt s i := by
  have ht : row F t ≠ 0 := by
    have h := par t
    simp [unitAt,Ne.symm hne] at h
    omega
  obtain ⟨v,hv⟩ := has_one hf ht
  obtain ⟨he,hs⟩ := single_edge hf hv
  by_cases hh : s = v
  · subst v
    refine ⟨edge t s,1,⟨he.flip,fun i j => ⟨?_,hs i j⟩⟩,?_,Or.inl rfl,?_⟩
    · have := he.nonneg i j
      have := hf.nonneg i j
      omega
    · have heq : used (edge t s) = edge t s := by
        funext i j
        have := he.bit i j
        unfold used
        split <;> omega
      rw [heq,row_edge]
      simp [unitAt,hne]
    · intro i
      simp
  have hd := remove hf he hs
  have pp : ∀ i, (row (minus F (edge t v)) i - unitAt s i - unitAt v i) % 2 = 0 := by
    intro i
    rw [row_minus,row_edge]
    have := par i
    omega
  obtain ⟨D,q,fit,deg,sign,eq⟩ := walk hd s v hh pp
  obtain ⟨fit',supp⟩ := combine hf he fit
  refine ⟨minus (edge t v) D, -q, fit',?_,by omega,?_⟩
  · have h : row (used (minus (edge t v) D)) s =
        row (edge t v) s + row (used D) s := by
      simp only [row,supp,sum_add_distrib]
    rw [h,deg,row_edge]
    simp [unitAt,hne,hh]
  · intro i
    rw [row_minus,row_edge,eq]
    ring
termination_by (total F).toNat
decreasing_by exact smaller hd

/-- Start at any nonisolated vertex, closing the first time we return. -/
lemma circuit {F : Mat V} (hf : Mask F) (par : ∀ i, row F i % 2 = 0)
    {s t : V} (ht : F s t = 1) :
    ∃ (D : Mat V) (q : ℤ), Fits F D ∧ row (used D) s = 2 ∧
      (q = 0 ∨ q = 2) ∧ ∀ i, row D i = q * unitAt s i := by
  have ne : s ≠ t := by intro e; subst t; rw [hf.diag] at ht; contradiction
  obtain ⟨he,hs⟩ := single_edge hf ht
  have hd := remove hf he hs
  have pp : ∀ i, (row (minus F (edge s t)) i - unitAt s i - unitAt t i) % 2 = 0 := by
    intro i
    rw [row_minus,row_edge]
    have := par i
    omega
  obtain ⟨D,q,fit,deg,sign,eq⟩ := walk hd s t ne pp
  obtain ⟨fit',supp⟩ := combine hf he fit
  refine ⟨minus (edge s t) D, 1-q, fit',?_,by omega,?_⟩
  · have h : row (used (minus (edge s t) D)) s =
        row (edge s t) s + row (used D) s := by
      simp only [row,supp,sum_add_distrib]
    rw [h,deg,row_edge]
    simp [unitAt,ne]
  · intro i
    rw [row_minus,row_edge,eq]
    ring
end Zykov
