import Cazenave.RankEntries
import Cazenave.RankParts

/-! Equality for adjacency shortens every three-step walk to an edge.
For the Laplacian, nonadjacency becomes an equivalence relation. -/
namespace RankBounds
open Matrix Real Finset SimpleGraph DiameterQuestion
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V] (G : SimpleGraph V)
  [DecidableRel G.Adj]

theorem adj_structure (hc : G.Connected)
    (eq : index G = (((G.adjMatrix ℝ).rank / 2 : ℕ) : ℝ) * rho G) :
    CompleteParts G ∧ (parts G).card = 2 := by
  have shared {x y z : V} (hx : G.Adj x y) (hz : G.Adj z y) :
      G.neighborFinset x = G.neighborFinset z := by
    ext w
    simp only [mem_neighborFinset]
    exact ⟨three_steps G hc eq hz hx.symm,three_steps G hc eq hx hz.symm⟩
  have dich (x y : V) : G.Adj x y ∨ G.neighborFinset x = G.neighborFinset y := by
    obtain ⟨p⟩ := hc x y
    induction p with
    | nil => exact Or.inr rfl
    | cons h _ ih =>
      rcases ih with a|e
      · exact Or.inr (shared h a.symm)
      · exact Or.inl ((same_row G e _).mp h.symm).symm
  refine ⟨fun i j => ⟨different G,fun h => (dich i j).resolve_right h⟩,?_⟩
  obtain ⟨x⟩ := (inferInstance : Nonempty V)
  obtain ⟨y,hxy⟩ := hc.preconnected.exists_adj_of_nontrivial x
  have sub : parts G ⊆ {G.neighborFinset x,G.neighborFinset y} := by
    intro s hs
    obtain ⟨z,_,rfl⟩ := mem_image.mp hs
    simp only [mem_insert,mem_singleton]
    exact (dich z x).elim (fun h => Or.inr (shared h hxy.symm)) Or.inl
  exact le_antisymm ((card_le_card sub).trans (by simp [different G hxy])) (two_parts G hc)

theorem lap_structure (hc : G.Connected)
    (eq : index G = (((G.adjMatrix ℝ).rank / 2 : ℕ) : ℝ) * mu G / 2) :
    CompleteParts G ∧ mu G = Fintype.card V := by
  have miss {x y z : V} (hy : ¬G.Adj x y) (hz : ¬G.Adj x z) : ¬G.Adj y z := by
    have m := lap_missing G hc eq x z
    rw [norm_off G hz,mul_zero] at m
    have h := (sum_eq_zero_iff_of_nonneg (fun k _ => norm_nn G k z)).mp
      m.symm y (mem_filter.mpr ⟨mem_univ _,hy⟩)
    exact fun a => ((norm_pos_iff G y z).mpr a).ne' h
  have same {x y : V} (a : ¬G.Adj x y) : G.neighborFinset x = G.neighborFinset y := by
    ext z
    simp only [mem_neighborFinset]
    have b : ¬G.Adj y x := mt Adj.symm a
    exact ⟨fun h => Classical.byContradiction (fun hz => miss b hz h),
      fun h => Classical.byContradiction (fun hz => miss a hz h)⟩
  refine ⟨fun i j => ⟨different G,fun h => Classical.byContradiction (fun a => h (same a))⟩,?_⟩
  obtain ⟨i⟩ := (inferInstance : Nonempty V)
  obtain ⟨j,hij⟩ := hc.preconnected.exists_adj_of_nontrivial i
  let U := univ.filter (fun k => ¬G.Adj i k)
  have e : (mu G - (G.degree i:ℝ)) * normAdj G i j =
      (U.card:ℝ) * normAdj G i j := by
    rw [lap_missing G hc eq,← nsmul_eq_mul,← sum_const]
    refine sum_congr rfl fun k hk => ?_
    have a := same (mem_filter.mp hk).2
    simp only [norm_entry,scale,adjMatrix_apply,same_degree G a,same_row G a j]
  have c : G.degree i + U.card = Fintype.card V := by
    unfold U
    rw [← card_neighborFinset_eq_degree,neighborFinset_eq_filter,
      card_filter_add_card_filter_not,card_univ]
  have cn : (G.degree i:ℝ) + U.card = Fintype.card V := by exact_mod_cast c
  have h := mul_right_cancel₀ ((norm_pos_iff G i j).mpr hij).ne' e
  linarith

end
end RankBounds
