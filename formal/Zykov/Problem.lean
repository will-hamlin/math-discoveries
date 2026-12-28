import Zykov.Layout

/-!
A graph is its 0/1 adjacency matrix. All vertex and part types are finite.
The conclusion uses a family of disjoint nonempty vertex sets indexed by
the desired cliques, and specifies all adjacencies on their union.
-/

namespace Zykov
open Finset
variable {V I : Type*} [Fintype V] [Fintype I]

def independent (A : Mat V) (S : Finset V) : Prop := ∀ u ∈ S, ∀ v ∈ S, A u v = 0

def bound (A : Mat V) (a : ℕ) : Prop := ∀ S, independent A S → S.card ≤ a

def regular (A : Mat V) (d : ℤ) : Prop := ∀ u, row A u = d

def feasible (V : Type*) [Fintype V] (d : ℤ) (a : ℕ) : Prop :=
  ∃ A : Mat V, Mask A ∧ regular A d ∧ bound A a

structure Copy (A : Mat V) (P : I → Finset V) (s : ℤ) : Prop where
  nonempty : ∀ i, (P i).Nonempty
  apart : ∀ i j, i ≠ j → Disjoint (P i) (P j)
  count : (∑ i, ((P i).card : ℤ)) = s
  even_sizes : balanced (fun i => ((P i).card : ℤ))
  induced : ∀ i j, ∀ u ∈ P i, ∀ v ∈ P j, u ≠ v → (A u v = 1 ↔ i = j)

/-- A graph with the requested regularity, independence bound and induced copy. -/
def realizes (V I : Type*) [Fintype V] [Fintype I] (d s : ℤ) : Prop :=
  ∃ (A : Mat V) (P : I → Finset V),
    Mask A ∧ regular A d ∧ bound A (Fintype.card I) ∧ Copy A P s

omit [Fintype V] in
lemma bound_of_columns {A : Mat V} (c : V → I)
    (hc : ∀ u v, u ≠ v → c u = c v → A u v = 1) : bound A (Fintype.card I) := by
  intro S hs
  rw [← card_univ]
  refine card_le_card_of_injOn c (fun i _ => mem_univ _) ?_
  intro u hu v hv eq
  by_contra ne
  have := hc u v ne eq
  have := hs u hu v hv
  omega

lemma partition (V : Type*) [Fintype V] [DecidableEq I] {p : I → ℤ}
    (hn : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = (Fintype.card V : ℤ)) :
    ∃ f : V → I, ∀ i, size f i = p i := by
  classical
  let W := Σ i : I, Fin (p i).toNat
  have eq : Fintype.card V = Fintype.card W := by
    have h : (Fintype.card W : ℤ) = ∑ i, p i := by
      simp only [W,Fintype.card_sigma,Fintype.card_fin,Nat.cast_sum,Int.toNat_of_nonneg (hn _)]
    omega
  let e := Fintype.equivOfCardEq eq
  refine ⟨fun v => (e v).1,fun i => ?_⟩
  let g : W → ℤ := fun w => if w.1 = i then 1 else 0
  calc
    _ = ∑ v, g (e v) := by simp [size,cell,g]
    _ = ∑ w, g w := Fintype.sum_equiv e _ _ (fun _ => rfl)
    _ = _ := by
      rw [Fintype.sum_sigma]
      rw [sum_eq_single i]
      · simp [g,Int.toNat_of_nonneg (hn i)]
      · intro j _ ne
        simp [g,ne]
      · simp

variable [DecidableEq V] [DecidableEq I]

def cliques (c : V → I) : Mat V := fun u v =>
  (if c v = c u then 1 else 0) - unitAt u v

omit [Fintype V] [Fintype I] in
lemma cliques_mask (c : V → I) : Mask (cliques c) := by
  constructor
  · intro u v
    simp [cliques,unitAt,eq_comm]
  · intro i
    simp [cliques,unitAt]
  · intro u v
    unfold cliques unitAt
    split_ifs <;> grind

omit [Fintype I] in
lemma cliques_row (c : V → I) (u : V) :
    row (cliques c) u = size c (c u) - 1 := by
  simp [row,cliques,size,cell,sum_sub_distrib]

omit [Fintype I] [Fintype V] in
lemma cliques_fill {B : Mat V} (hb : Mask B) (c : V → I)
    (miss : ∀ u v, c u = c v → B u v = 0) :
    Mask (fun u v => B u v + cliques c u v) ∧
      ∀ u v, u ≠ v → c u = c v → B u v + cliques c u v = 1 := by
  have h := cliques_mask c
  constructor
  · refine ⟨fun i j => by rw [hb.flip i j,h.flip i j],
      fun i => by simp [hb.diag i,h.diag i],fun i j => ?_⟩
    by_cases e : c i = c j
    · rw [miss _ _ e,zero_add]
      exact h.bit _ _
    · have ne : j ≠ i := by intro t; subst j; contradiction
      simp [cliques,unitAt,ne,Ne.symm e,hb.bit i j]
  · intro i j ne e
    simp [miss i j e,cliques,unitAt,Ne.symm ne,e]

end Zykov
