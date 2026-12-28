import Zykov.Graphs

/-! A balanced family of parts gives an isomorphism with the complement
of mathlib's canonical Turán graph, on exactly the selected vertices. -/

namespace Zykov
open Finset SimpleGraph
open scoped Classical

variable {V : Type*} {A : Mat V} {a s : ℕ} {P : Fin a → Finset V}

lemma Copy.distinct (c : Zykov.Copy A P s) : Function.Injective P := by
  intro i j eq
  obtain ⟨u,hu⟩ := c.nonempty i
  by_contra ne
  exact disjoint_left.mp (c.apart i j ne) hu (by rw [← eq]; exact hu)

lemma Copy.partition (c : Zykov.Copy A P s) :
    ∃ (S : Finset V) (Q : Finpartition S),
      S.card = s ∧ Q.parts = univ.image P ∧ Q.IsEquipartition := by
  let S := univ.biUnion P
  let parts := univ.image P
  have sub : ∀ T ∈ parts, T ⊆ S := by
    intro T hT
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hT
    exact fun u hu => mem_biUnion.mpr ⟨i,hi,hu⟩
  have uniq : ∀ u ∈ S, ∃! T, T ∈ parts ∧ u ∈ T := by
    intro u hu
    obtain ⟨i,hi,hui⟩ := mem_biUnion.mp hu
    refine ⟨P i,⟨mem_image_of_mem _ hi,hui⟩,?_⟩
    rintro T ⟨hT,ht⟩
    obtain ⟨j,_,rfl⟩ := mem_image.mp hT
    have e : i = j := by
      by_contra ne
      exact disjoint_left.mp (c.apart _ _ ne) hui ht
    rw [e]
  have ne : ∅ ∉ parts := by
    intro e
    obtain ⟨i,_,hi⟩ := mem_image.mp e
    exact (c.nonempty i).ne_empty hi
  let Q := Finpartition.ofExistsUnique parts sub uniq ne
  refine ⟨S,Q,?_,rfl,?_⟩
  · have count := c.count
    have dp : (↑(univ : Finset (Fin a)) : Set (Fin a)).PairwiseDisjoint P :=
      fun i _ j _ e => c.apart i j e
    unfold S
    rw [card_biUnion dp]
    exact_mod_cast count
  · intro T U ht hu
    change T ∈ univ.image P at ht
    change U ∈ univ.image P at hu
    obtain ⟨i,_,rfl⟩ := mem_image.mp ht
    obtain ⟨j,_,rfl⟩ := mem_image.mp hu
    have := c.even_sizes i j
    dsimp only at this
    omega

lemma Copy.isomorphism (c : Zykov.Copy A P s) (h : Mask A) :
    ∃ S : Finset V, S.card = s ∧
      Nonempty ((asGraph h).induce (S : Set V) ≃g (turanGraph s a)ᶜ) := by
  obtain ⟨S,Q,eq,parts,balanced⟩ := c.partition
  have number : Q.parts.card = a := by
    rw [parts,card_image_of_injective _ c.distinct,card_univ,Fintype.card_fin]
  have identify : ∀ x : S, ∃ i, Q.part (x : V) = P i ∧ (x : V) ∈ P i := by
    intro x
    have ht := Q.part_mem.mpr x.property
    rw [parts] at ht
    obtain ⟨i,_,hi⟩ := mem_image.mp ht
    exact ⟨i,hi.symm,hi.symm ▸ Q.mem_part x.property⟩
  have adj : ∀ x y : S, (asGraph h).Adj x y ↔
      x ≠ y ∧ Q.part (x : V) = Q.part (y : V) := by
    intro x y
    obtain ⟨i,hi,hx⟩ := identify x
    obtain ⟨j,hj,hy⟩ := identify y
    rw [hi,hj,c.distinct.eq_iff]
    by_cases ne : x = y
    · subst y; simp
    have n : (x : V) ≠ (y : V) := fun e => ne (Subtype.ext e)
    rw [and_iff_right ne]
    exact c.induced i j _ hx _ hy n
  obtain ⟨e,preserve⟩ := balanced.exists_partPreservingEquiv
  refine ⟨S,eq,?_⟩
  rw [← eq]
  refine ⟨e,?_⟩
  intro x y
  change ((turanGraph S.card a)ᶜ.Adj (e x) (e y)) ↔ (asGraph h).Adj (x : V) (y : V)
  have iff := preserve x y
  rw [number] at iff
  rw [compl_adj,turanGraph_adj,not_ne_iff,adj,iff]
  simp only [ne_eq,e.injective.eq_iff]

end Zykov
