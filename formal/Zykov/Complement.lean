import Zykov.Problem

/-! Passing between independence at most two and triangle-free complements. -/

namespace Zykov
open Finset
variable {V : Type*} [DecidableEq V]

def anti (A : Mat V) : Mat V := fun u v => 1 - unitAt u v - A u v

def triangleFree (A : Mat V) (W : Finset V) : Prop :=
  ∀ u ∈ W, ∀ v ∈ W, ∀ w ∈ W, A u v = 1 → A u w = 1 → A v w = 1 → False

def restricted (A : Mat V) (W : Finset V) (d : ℤ) :=
  ∀ u ∈ W, ∑ v ∈ W, A u v = d

def boundedOn (A : Mat V) (W : Finset V) (a : ℕ) :=
  ∀ S ⊆ W, independent A S → S.card ≤ a

variable {A : Mat V} {d : ℤ} {W : Finset V}

lemma Mask.anti (h : Mask A) : Mask (Zykov.anti A) := by
  constructor
  · intro u v
    simp [Zykov.anti,unitAt,eq_comm,h.flip u v]
  · intro i
    simp [Zykov.anti,unitAt,h.diag i]
  · intro u v
    by_cases e : u = v
    · subst v
      simp [Zykov.anti,unitAt,h.diag u]
    · have := h.bit u v
      simp [Zykov.anti,unitAt,Ne.symm e]
      omega

lemma anti_off {u v : V} (ne : u ≠ v) : anti A u v = 1 - A u v := by
  simp [anti,unitAt,Ne.symm ne]

lemma restricted.anti (h : restricted A W d) :
    restricted (Zykov.anti A) W ((W.card : ℤ) - 1 - d) := by
  intro u hu
  simp [Zykov.anti,sum_sub_distrib,unitAt,hu,h u hu]

omit [DecidableEq V] in
lemma Mask.ne {u v : V} (h : Mask A) (a : A u v = 1) : u ≠ v := by
  intro e; subst v; rw [h.diag] at a; omega

lemma tri_of_bound (h : Mask A) (b : boundedOn A W 2) : triangleFree (anti A) W := by
  intro u hu v hv w hw uv uw vw
  have ne₁ := h.anti.ne uv
  have ne₂ := h.anti.ne uw
  have ne₃ := h.anti.ne vw
  rw [anti_off ne₁] at uv
  rw [anti_off ne₂] at uw
  rw [anti_off ne₃] at vw
  have i : independent A {u,v,w} := by
    have z₁ : A u v = 0 := by omega
    have z₂ : A u w = 0 := by omega
    have z₃ : A v w = 0 := by omega
    intro x hx y hy
    simp only [mem_insert,mem_singleton] at hx hy
    rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;>
      first | exact h.diag _ | assumption | rw [h.flip]; assumption
  have sub : ({u,v,w} : Finset V) ⊆ W := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl <;> assumption
  have a := b {u,v,w} sub i
  simp [ne₁,ne₂,ne₃] at a

variable [Fintype V]

lemma regular.anti (h : regular A d) :
    regular (Zykov.anti A) ((Fintype.card V : ℤ) - 1 - d) := by
  intro u
  have := h u
  unfold row at this
  simp [row,Zykov.anti,sum_sub_distrib,this]

lemma bound_of_tri (h : triangleFree A univ) : bound (anti A) 2 := by
  intro S hs
  by_contra bad
  obtain ⟨u,hu,v,hv,w,hw,a,b,c⟩ := two_lt_card.mp (lt_of_not_ge bad)
  have e : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → A u v = 1 := by
    intro x hx y hy ne
    have eq := hs x hx y hy
    rw [anti_off ne] at eq
    omega
  exact h _ (mem_univ _) _ (mem_univ _) _ (mem_univ _)
    (e u hu v hv a) (e u hu w hw b) (e v hv w hw c)

omit [Fintype V] in
lemma pair_copy {P Q : Finset V} {s : ℤ}
    (p : 0 < (P.card : ℤ)) (q : (P.card : ℤ) ≤ Q.card) (near : (Q.card : ℤ) ≤ P.card+1)
    (cnt : (P.card : ℤ) + Q.card = s)
    (dj : Disjoint P Q)
    (pp : independent A P) (qq : independent A Q)
    (pq : ∀ u ∈ P, ∀ v ∈ Q, A u v = 1) (ha : Mask A) :
    Copy (anti A) (fun i : Fin 2 => if i = 0 then P else Q) s := by
  have cases₂ : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  constructor
  · intro i
    apply card_pos.mp
    split <;> omega
  · intro i j ne
    rcases cases₂ i with rfl|rfl <;> rcases cases₂ j with rfl|rfl <;>
      first | exact (ne rfl).elim | exact dj | exact dj.symm
  · have eu : (univ : Finset (Fin 2)) = {0,1} := by decide
    rw [eu]
    simpa using cnt
  · intro i j
    dsimp only
    split_ifs <;> omega
  · intro i j u hu v hv ne
    rw [anti_off ne]
    rcases cases₂ i with rfl|rfl <;> rcases cases₂ j with rfl|rfl <;>
      simp at hu hv ⊢
    · simp [pp u hu v hv]
    · simp [pq u hu v hv]
    · simp [ha.flip u v,pq v hv u hu]
    · simp [qq u hu v hv]

end Zykov
