import Zykov.Necessary

/-!
Galvin and Marmorino, *Counting independent sets in regular graphs with
bounded independence number*, arXiv:2410.19959v1, Question 6.3.

Vertices are Fin n. See Problem.lean for the graph, independence and
induced-copy definitions. In particular, Copy specifies BOTH edges and
nonedges between all distinct selected vertices.
-/

namespace Zykov
open Finset

/-- One representative per part is an independent set. -/
lemma Copy.transversal {V I : Type*} [Fintype I] {A : Mat V} {P : I → Finset V} {s : ℤ}
    (c : Copy A P s) (h : Mask A) :
    ∃ S : Finset V, independent A S ∧ S.card = Fintype.card I := by
  classical
  choose f hf using c.nonempty
  have inj : Function.Injective f := by
    intro i j e
    by_contra ne
    exact disjoint_left.mp (c.apart i j ne) (hf i) (by rw [e]; exact hf j)
  refine ⟨univ.image f,?_,by rw [card_image_of_injective _ inj,card_univ]⟩
  intro u hu v hv
  obtain ⟨i,_,rfl⟩ := mem_image.mp hu
  obtain ⟨j,_,rfl⟩ := mem_image.mp hv
  by_cases e : i = j
  · subst j
    exact h.diag _
  · have not_one : A (f i) (f j) ≠ 1 :=
      fun a => e ((c.induced i j _ (hf i) _ (hf j) (inj.ne e)).mp a)
    have := h.bit (f i) (f j)
    omega

/-- Exact numerical characterization in the nonempty-parts range. -/
theorem feasible_iff {n d a : ℕ} (hd : 1 ≤ d) (ha : 1 ≤ a)
    (norm : a ≤ min (n/2) (n-d)) (lt : d < n) :
    feasible (Fin n) d a ↔ Criteria n d a := by
  have nv : (Fintype.card (Fin n) : ℤ) = n := by simp
  have hs : (a : ℤ) ≤ target n d := by unfold target; omega
  constructor
  · exact necessary nv (by omega)
  · intro h
    obtain ⟨A,_,m,r,b,_⟩ := sufficient _ nv ha hs h
    exact ⟨A,m,r,by simpa using b⟩

/-- Question 6.3. Every feasible triple has a realization with the prescribed
induced balanced union of a cliques. Its independence number is exactly a. -/
theorem question_6_3 {n d a : ℕ} (hd : 1 ≤ d) (lt : d < n) (ha : 1 ≤ a)
    (norm : a ≤ min (n/2) (n-d)) (exists_graph : feasible (Fin n) d a) :
    ∃ (A : Mat (Fin n)) (P : Fin a → Finset (Fin n)),
      Mask A ∧ regular A d ∧ bound A a ∧
      Copy A P (↑(min (n/2) (n-d)) : ℤ) ∧
      ∃ S, independent A S ∧ S.card = a := by
  have nv : (Fintype.card (Fin n) : ℤ) = n := by simp
  have hs : (a : ℤ) ≤ target n d := by unfold target; omega
  have he : target n d = (↑(min (n/2) (n-d)) : ℤ) := by unfold target; omega
  have h := (feasible_iff hd ha norm lt).mp exists_graph
  obtain ⟨A,P,m,r,b,c⟩ := sufficient _ nv ha hs h
  rw [he] at c
  refine ⟨A,P,m,r,by simpa using b,c,?_⟩
  simpa using c.transversal m

/-- With a larger input bound the same answer holds after discarding empty
parts. No positive-degree regular graph can attain the larger bound. -/
theorem normalized_question {n d a : ℕ} (hd : 1 ≤ d) (lt : d < n) (ha : 1 ≤ a)
    (f : feasible (Fin n) d a) :
    let s := min (n/2) (n-d)
    ∃ (A : Mat (Fin n)) (P : Fin (min a s) → Finset (Fin n)),
      Mask A ∧ regular A d ∧ bound A a ∧ Copy A P s := by
  intro s
  have ha' : 1 ≤ min a s := by unfold s; omega
  have fn : feasible (Fin n) d (min a s) := by
    obtain ⟨A,h,r,b⟩ := f
    refine ⟨A,h,r,fun T i => le_min (b T i) ?_⟩
    have e := independence_limit h r (by omega) (by rw [Fintype.card_fin]; omega) i
    rw [Fintype.card_fin,target] at e
    unfold s
    omega
  obtain ⟨A,P,m,r,b,c,_⟩ := question_6_3 hd lt ha' (min_le_right _ _) fn
  exact ⟨A,P,m,r,fun T i => le_trans (b T i) (min_le_left _ _),c⟩

end Zykov
