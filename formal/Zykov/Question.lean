import Zykov.Induced

/-!
Galvin–Marmorino Question 6.3 in the language of mathlib.
The theorem statement uses no custom graph definitions. A positive answer
is uniform in n, d and a. Where a exceeds the requested order s, the Turán
graph is complete, so its complement consists of s isolated vertices.
-/

namespace Zykov
open Finset SimpleGraph
open scoped Classical
variable {n a d s : ℕ}

/-- An independent set gives the required induced graph whenever s ≤ a. -/
private lemma edgeless_copy {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    (e : S.card = s) (ind : G.IsIndepSet S) (b : G.indepNum ≤ a) :
    Nonempty (G.induce (S : Set (Fin n)) ≃g (turanGraph s a)ᶜ) := by
  have le := ind.card_le_indepNum.trans b
  have eq : turanGraph s a = ⊤ := turanGraph_eq_top.mpr (Or.inr (by omega))
  let f : S ≃ Fin s := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,e])
  refine ⟨f,?_⟩
  intro u v
  change (turanGraph s a)ᶜ.Adj (f u) (f v) ↔ G.Adj (u : Fin n) (v : Fin n)
  rw [eq,compl_adj,top_adj]
  have na : ¬G.Adj (u : Fin n) (v : Fin n) := by
    intro h
    exact (isIndepSet_iff G).mp ind u.property v.property h.ne h
  tauto

/-- An affirmative answer to Question 6.3 of Galvin and Marmorino
(arXiv:2410.19959v1). The complement of the Turán graph is the balanced
disjoint union of cliques. -/
theorem galvin_marmorino (n d a : ℕ)
    (feasible_input : ∃ G : SimpleGraph (Fin n), G.IsRegularOfDegree d ∧ G.indepNum ≤ a) :
    let s := min (n/2) (n-d)
    ∃ H : SimpleGraph (Fin n), H.IsRegularOfDegree d ∧ H.indepNum ≤ a ∧
      ∃ S : Finset (Fin n), S.card = s ∧
        Nonempty (H.induce (S : Set (Fin n)) ≃g (turanGraph s a)ᶜ) := by
  intro s
  have eq : s = min (n/2) (n-d) := rfl
  obtain ⟨G,hr,hb⟩ := feasible_input
  by_cases trivial_case : s = 0 ∨ d = 0
  · obtain ⟨S,_,hs⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := s)
      (by rw [card_univ,Fintype.card_fin]; omega)
    have independent : G.IsIndepSet S := by
      rw [isIndepSet_iff]
      intro u hu v _ _ adj
      have pos := (degree_pos_iff_exists_adj G u).mpr ⟨v,adj⟩
      rw [hr u] at pos
      have sc := card_pos.mpr (show S.Nonempty from ⟨u,hu⟩)
      omega
    exact ⟨G,hr,hb,S,hs,edgeless_copy hs independent hb⟩
  have lt : d < n := by omega
  have pos : 1 ≤ d := by omega
  let u : Fin n := ⟨0,by omega⟩
  have single : G.IsIndepSet (↑({u} : Finset (Fin n))) := by
    rw [isIndepSet_iff]
    simp
  have ha : 1 ≤ a := by simpa using single.card_le_indepNum.trans hb
  have f := feasible_graph_iff.mpr (show ∃ J : SimpleGraph (Fin n),
    J.IsRegularOfDegree d ∧ J.indepNum ≤ a from ⟨G,hr,hb⟩)
  obtain ⟨A,P,m,r,b,c⟩ := normalized_question pos lt ha f
  have link : ∀ u v, A u v = 1 ↔ (asGraph m).Adj u v := fun _ _ => Iff.rfl
  obtain ⟨S,hS,iso⟩ := c.isomorphism m
  have same : turanGraph s (min a s) = turanGraph s a := by
    rcases le_total a s with h|h
    · rw [min_eq_left h]
    · rw [min_eq_right h,turanGraph_eq_top.mpr (Or.inr le_rfl),turanGraph_eq_top.mpr (Or.inr h)]
  refine ⟨asGraph m,(degree_iff m link d).mp r,(bound_iff m link a).mp b,S,hS,?_⟩
  rw [← same]
  exact iso

/-- In the normalized range the numerical test also characterizes existence
in standard graph notation. -/
theorem graph_criteria {n d a : ℕ} (hd : 1 ≤ d) (lt : d < n) (ha : 1 ≤ a)
    (norm : a ≤ min (n/2) (n-d)) :
    (∃ G : SimpleGraph (Fin n), G.IsRegularOfDegree d ∧ G.indepNum ≤ a) ↔
      Even (n*d) ∧ n ≤ a*(d+1) ∧
      (a = 2 → Odd n → 5*(n-d-1) ≤ 2*n) ∧
      (3 ≤ a → n = a*(d+1)-1 → d = 2) := by
  rw [← feasible_graph_iff,feasible_iff hd ha norm lt]
  have prod : 0 < a*(d+1) := Nat.mul_pos ha (by omega)
  have ce : (a : ℤ)*(d+1) = (↑(a*(d+1)) : ℤ) := by simp
  have de : (n : ℤ)*d = (↑(n*d) : ℤ) := by simp
  rw [Nat.even_iff,Nat.odd_iff]
  constructor
  · intro h
    obtain ⟨h₁,h₂,h₃,h₄⟩ := h
    rw [ce] at h₂ h₄
    rw [de] at h₁
    refine ⟨by omega,by omega,?_,?_⟩
    · intro two odd; have := h₃ two (by omega); omega
    · intro many eq; have := h₄ many (by omega); omega
  · rintro ⟨h₁,h₂,h₃,h₄⟩
    constructor
    · rw [de]; omega
    · rw [ce]; omega
    · intro two odd; have := h₃ two (by omega); omega
    · rw [ce]; intro many eq; have := h₄ many (by omega); omega

end Zykov
