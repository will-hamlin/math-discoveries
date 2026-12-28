import Zykov.Problem

/-! Relabeling finite realizations, complete graphs and disjoint sums. -/

namespace Zykov
open Finset Sum
variable {V W I J : Type*} [Fintype V] [Fintype W] [Fintype I] [Fintype J]
variable {d s t : ℤ}

lemma realizes.relabel (h : realizes V I d s) (W J : Type*) [Fintype W] [Fintype J]
    (hv : Fintype.card W = Fintype.card V) (hi : Fintype.card J = Fintype.card I) :
    realizes W J d s := by
  classical
  let e := Fintype.equivOfCardEq hv
  let f := Fintype.equivOfCardEq hi
  obtain ⟨A,P,m,reg,hb,c⟩ := h
  refine ⟨fun u v => A (e u) (e v), fun j => (P (f j)).map e.symm.toEmbedding,
    ⟨fun _ _ => m.flip _ _,fun _ => m.diag _,fun _ _ => m.bit _ _⟩,?_,?_,?_⟩
  · intro u
    exact (Fintype.sum_equiv e (fun v => A (e u) (e v)) (A (e u)) (fun _ => rfl)).trans (reg _)
  · intro S hS
    rw [hi,← card_map e.toEmbedding]
    apply hb
    intro u hu v hv
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hu
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hv
    exact hS x hx y hy
  · constructor
    · exact fun _ => (c.nonempty _).map
    · intro i j ne
      exact (disjoint_map _).mpr (c.apart _ _ (f.injective.ne ne))
    · simp only [card_map]
      exact (Fintype.sum_equiv f _ (fun i => ((P i).card : ℤ)) (fun _ => rfl)).trans c.count
    · intro i j
      simp only [card_map]
      exact c.even_sizes _ _
    · intro i j u hu v hv ne
      obtain ⟨x,hx,rfl⟩ := mem_map.mp hu
      obtain ⟨y,hy,rfl⟩ := mem_map.mp hv
      have xy : x ≠ y := fun eq => ne (by rw [eq])
      simpa using c.induced _ _ x hx y hy xy

theorem complete_graph (V : Type*) [Fintype V] (e : (Fintype.card V : ℤ) - 1 = d)
    (pos : 1 ≤ s) (le : s ≤ (Fintype.card V : ℤ)) : realizes V (Fin 1) d s := by
  classical
  let f := fun _ : V => (0 : Fin 1)
  obtain ⟨P,_,eq⟩ := take_subset (S := (univ : Finset V)) (k := s) (by omega) (by simpa using le)
  have edges : ∀ u v, u ≠ v → f u = f v → cliques f u v = 1 := by
    intro u v ne _
    simp [cliques,f,unitAt,Ne.symm ne]
  refine ⟨cliques f,fun _ => P,cliques_mask f,?_,bound_of_columns f edges,?_⟩
  · intro u
    rw [cliques_row,← e]
    simp [size,cell,f]
  · constructor
    · intro _
      exact card_pos.mp (by omega)
    · intro i j ne
      exact (ne (Subsingleton.elim _ _)).elim
    · simp [eq]
    · intro i j
      dsimp
      omega
    · intro i j u _ v _ ne
      exact iff_of_true (edges u v ne rfl) (Subsingleton.elim _ _)

omit [Fintype V] in
lemma Copy.short {A : Mat V} {P : I → Finset V} (c : Copy A P s)
    (h : s ≤ 2 * (Fintype.card I : ℤ)) (i : I) : ((P i).card : ℤ) ≤ 2 := by
  by_contra bad
  have e : (∑ _ : I, (2 : ℤ)) < ∑ j, ((P j).card : ℤ) := by
    refine sum_lt_sum (f := fun _ => 2) (g := fun j => ((P j).card : ℤ)) ?_
      ⟨i,mem_univ i,by omega⟩
    intro j _
    have := c.even_sizes i j
    dsimp only at this
    omega
  rw [c.count,sum_const,card_univ,nsmul_eq_mul] at e
  omega

def separate (A : Mat V) (B : Mat W) : Mat (V ⊕ W)
  | inl u, inl v => A u v
  | inr u, inr v => B u v
  | _, _ => 0

def combineParts (P : I → Finset V) (Q : J → Finset W) : (I ⊕ J) → Finset (V ⊕ W)
  | inl i => (P i).map Function.Embedding.inl
  | inr j => (Q j).map Function.Embedding.inr

omit [Fintype V] [Fintype W] in
lemma copy_sum {A : Mat V} {B : Mat W} {P : I → Finset V} {Q : J → Finset W}
    (cp : Copy A P s) (cq : Copy B Q t)
    (hs : s ≤ 2 * (Fintype.card I : ℤ)) (ht : t ≤ 2 * (Fintype.card J : ℤ)) :
    Copy (separate A B) (combineParts P Q) (s+t) := by
  have dj : ∀ i j, Disjoint (combineParts P Q (inl i)) (combineParts P Q (inr j)) := by
    intro i j
    refine disjoint_left.mpr fun v hv hv' => ?_
    obtain ⟨x,_,rfl⟩ := mem_map.mp hv
    obtain ⟨y,_,e⟩ := mem_map.mp hv'
    contradiction
  constructor
  · rintro (i|i)
    · exact (cp.nonempty i).map
    · exact (cq.nonempty i).map
  · rintro (i|i) (j|j) ne
    · exact (disjoint_map _).mpr (cp.apart i j (by simpa using ne))
    · exact dj _ _
    · exact (dj _ _).symm
    · exact (disjoint_map _).mpr (cq.apart i j (by simpa using ne))
  · rw [Fintype.sum_sum_type]
    simp only [combineParts,card_map,cp.count,cq.count]
  · rintro (i|i) (j|j) <;> simp only [combineParts,card_map]
    · exact cp.even_sizes _ _
    · have := cp.short hs i
      have := card_pos.mpr (cq.nonempty j)
      omega
    · have := cq.short ht i
      have := card_pos.mpr (cp.nonempty j)
      omega
    · exact cq.even_sizes _ _
  · rintro (i|i) (j|j) u hu v hv ne <;> simp only [combineParts] at hu hv
    all_goals
      obtain ⟨x,hx,rfl⟩ := mem_map.mp hu
      obtain ⟨y,hy,rfl⟩ := mem_map.mp hv
      simp [separate]
    · exact cp.induced i j x hx y hy (by intro e; subst y; exact ne rfl)
    · exact cq.induced i j x hx y hy (by intro e; subst y; exact ne rfl)

theorem realizes.union (h : realizes V I d s) (g : realizes W J d t)
    (hs : s ≤ 2 * (Fintype.card I : ℤ)) (ht : t ≤ 2 * (Fintype.card J : ℤ)) :
    realizes (V ⊕ W) (I ⊕ J) d (s+t) := by
  obtain ⟨A,P,ha,ra,ba,cp⟩ := h
  obtain ⟨B,Q,hb,rb,bb,cq⟩ := g
  refine ⟨separate A B,combineParts P Q,?_,?_,?_,copy_sum cp cq hs ht⟩
  · constructor
    · rintro (i|i) (j|j) <;> first | rfl | exact ha.flip _ _ | exact hb.flip _ _
    · rintro (i|i) <;> first | exact ha.diag _ | exact hb.diag _
    · rintro (i|i) (j|j) <;> first | exact ha.bit _ _ | exact hb.bit _ _ | simp [separate]
  · rintro (u|u) <;> rw [row,Fintype.sum_sum_type] <;> simp [separate]
    · exact ra u
    · exact rb u
  · intro S hi
    have h₁ : independent A S.toLeft :=
      fun u hu v hv => hi _ (mem_toLeft.mp hu) _ (mem_toLeft.mp hv)
    have h₂ : independent B S.toRight :=
      fun u hu v hv => hi _ (mem_toRight.mp hu) _ (mem_toRight.mp hv)
    rw [Fintype.card_sum,← card_toLeft_add_card_toRight]
    exact Nat.add_le_add (ba _ h₁) (bb _ h₂)

end Zykov
