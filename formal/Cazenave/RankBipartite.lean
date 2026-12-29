import Cazenave.RankStructure

/-! In a complete bipartite graph, the degrees at the ends of any
edge multiply to the number of edges. This computes both R and ρ. -/
namespace RankBounds
open Matrix Real Finset SimpleGraph DiameterQuestion
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
  [DecidableRel G.Adj]

theorem edge_product (p : CompleteParts G) (t : (parts G).card = 2)
    {x y : V} (h : G.Adj x y) : G.degree x * G.degree y = G.edgeFinset.card := by
  have split : {G.neighborFinset x,G.neighborFinset y} = parts G := by
    apply eq_of_subset_of_card_le
    · intro s hs
      simp only [mem_insert,mem_singleton] at hs
      rcases hs with rfl|rfl
      · exact in_parts G x
      · exact in_parts G y
    · simp [different G h,t]
  have alt (z : V) : G.neighborFinset z = G.neighborFinset x ∨
      G.neighborFinset z = G.neighborFinset y := by
    have a := in_parts G z
    rw [← split,mem_insert,mem_singleton] at a
    exact a
  have total {u v : V} (all : ∀ z, G.neighborFinset z = G.neighborFinset u ∨
      G.neighborFinset z = G.neighborFinset v) :
      ∑ z ∈ G.neighborFinset u, G.degree z = G.degree u * G.degree v := by
    rw [← card_neighborFinset_eq_degree G u,← smul_eq_mul,← sum_const]
    refine sum_congr rfl fun z hz => same_degree G ((all z).resolve_left (different G ?_))
    exact (show G.Adj u z by simpa using hz).symm
  have off : univ.filter (fun z => ¬G.Adj x z) = G.neighborFinset y := by
    ext z
    simp only [mem_filter,mem_univ,true_and,mem_neighborFinset]
    rcases alt z with a | a
    · simp [p x z,p y z,a,(different G h).symm]
    · simp [p x z,p y z,a,different G h]
  have e := G.sum_degrees_eq_twice_card_edges
  rw [← sum_filter_add_sum_filter_not univ (G.Adj x) (fun z => G.degree z),off,
    ← neighborFinset_eq_filter,total alt,total (u := y) (v := x) (fun z => (alt z).symm),
    Nat.mul_comm (G.degree y)] at e
  omega

variable [Nontrivial V]

theorem bip_values (hc : G.Connected) (p : CompleteParts G) (t : (parts G).card = 2) :
    index G = √(G.edgeFinset.card:ℝ) ∧ rho G = √(G.edgeFinset.card:ℝ) := by
  have prod {u v : V} (h : G.Adj u v) :
      (G.degree u : ℝ) * G.degree v = G.edgeFinset.card := by
    exact_mod_cast edge_product G p t h
  have total : index G = √(G.edgeFinset.card:ℝ) := by
    calc
      _ = ∑ _e ∈ G.edgeFinset, 1/√(G.edgeFinset.card:ℝ) := by
        refine sum_congr rfl ?_
        rintro ⟨u,v⟩ he
        change 1/√((G.degree u : ℝ) * G.degree v) = _
        rw [prod (G.mem_edgeFinset.mp he : G.Adj u v)]
      _ = _ := by
        rw [sum_const,nsmul_eq_mul,mul_one_div]
        exact Real.div_sqrt
  refine ⟨total,le_antisymm ?_ ?_⟩
  · have pos (u : V) : 0 < √(G.degree u:ℝ) := by
      have hd := hc.preconnected.degree_pos_of_nontrivial u
      positivity
    apply adj_upper _ _ pos
    intro u
    apply le_of_mul_le_mul_right _ (pos u)
    rw [sum_mul,mul_assoc,← sq,Real.sq_sqrt (by positivity),mul_comm,
        ← card_neighborFinset_eq_degree G u,← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro v hv
    have h : G.Adj u v := by simpa using hv
    rw [card_neighborFinset_eq_degree,← Real.sqrt_mul (by positivity),prod h.symm]
  · have b := adj_bound G hc
    rw [rank_parts G hc p,t,total] at b
    norm_num at b
    exact b

end
end RankBounds
