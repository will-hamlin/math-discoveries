import Cazenave.RankQuestion
import Cazenave.EdgeSum
import Cazenave.Second
import Cazenave.RemovalBound

/-! Apply the combinatorial bound to every nonstar of order at least seven. -/
namespace RandicGap.Removal
open SimpleGraph Matrix Finset Real DiameterGap DiameterQuestion RankQuestion
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V]

theorem fill {z : V} {S : Finset V} (h : ∀ v, v = z ∨ v ∈ S) : insert z S = univ := by
  ext v
  exact iff_of_true (mem_insert.mpr (h v)) (mem_univ _)

variable [DecidableEq V] [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem rank_form (hc : G.Connected) :
    lhs G = (Fintype.card V:ℝ) - 1 + second G := by
  have he : ((G.lapMatrix ℝ).rank:ℝ)+1 = Fintype.card V := by exact_mod_cast lap_rank G hc
  unfold lhs second
  rw [← he,add_sub_cancel_right]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem center (hc : G.Connected) (z : V) (h : ∀ u v, G.Adj u v → u=z ∨ v=z) :
    star G := by
  have ha (u : V) (hu : u ≠ z) : G.Adj u z := by
    obtain ⟨v,hv⟩ := hc.preconnected.exists_adj_of_nontrivial u
    rwa [← (h u v hv).resolve_left hu]
  refine ⟨z,fun u v ↦ ⟨fun huv ↦ ⟨huv.ne,h u v huv⟩,?_⟩⟩
  rintro ⟨hneq,rfl | rfl⟩
  · exact (ha v hneq.symm).symm
  · exact ha u hneq

omit [DecidableRel G.Adj] in
theorem remaining (hc : G.Connected) (hn : ¬star G) (z : V) :
    0 < volume G (univ.erase z) := by
  by_contra! h
  apply hn
  apply center G hc z
  intro u v huv
  by_contra! hp
  have hu : u ∈ (univ.erase z : Finset V) := mem_erase.mpr ⟨hp.1,mem_univ _⟩
  have hv : v ∈ (univ.erase z : Finset V) := mem_erase.mpr ⟨hp.2,mem_univ _⟩
  have hl : 0 < volume G (univ.erase z) :=
    sum_pos' (fun w _ ↦ by unfold deg; positivity)
      ⟨u,hu,(mem_active.mp (incident (mem_nbr.mpr ⟨hv,huv⟩) hu)).2⟩
  exact h.not_gt hl

theorem large_nonstar (hc : G.Connected) (hn : ¬star G) (hs : 7 ≤ Fintype.card V) :
    lhs G < (index G)^2 := by
  obtain ⟨z,hz⟩ := G.exists_maximal_degree_vertex
  let S := (univ : Finset V).erase z
  have he : ∀ v, v=z ∨ v ∈ S := fun v ↦ or_iff_not_imp_left.mpr fun h ↦ mem_erase.mpr ⟨h,mem_univ v⟩
  have hi := fill he
  have hS : S.card = Fintype.card V - 1 := by simp [S]
  have hz' : z ∉ S := notMem_erase _ _
  have hd : deg G S z = G.maxDegree := by
    have ht := bump (G:=G) hz' z
    rw [hi,univ_degree,← hz,if_neg G.irrefl,zero_add] at ht
    exact ht.symm
  have hl : ∀ v ∈ (univ:Finset V), 1 ≤ deg G univ v := by
    intro v _
    rw [univ_degree]
    exact_mod_cast hc.preconnected.degree_pos_of_nontrivial v
  have hu : ∀ v ∈ (univ:Finset V), deg G univ v ≤ deg G S z := by
    intro v _
    rw [hd,univ_degree]
    exact_mod_cast G.degree_le_maxDegree v
  have hr := deletion hz' (by omega : 6 ≤ S.card) (by rw [hi]; exact hl)
    (by rw [hi]; exact hu) (remaining G hc hn z)
  rw [hi,hS,Nat.cast_sub (by omega),Nat.cast_one] at hr
  rw [rank_form G hc,index_eq_randic]
  exact lt_of_le_of_lt (add_le_add le_rfl (second_bound G z)) hr

theorem singular_nonneg (hd : (G.adjMatrix ℝ).det = 0) : 0 ≤ second G := by
  let A := G.isHermitian_adjMatrix ℝ
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin _)
  let j : Fin (Fintype.card V) := ⟨1,Fintype.one_lt_card⟩
  have he : ∏ i, A.eigenvalues i = 0 := by simpa using A.det_eq_prod_eigenvalues.symm.trans hd
  obtain ⟨w,_,hw⟩ := prod_eq_zero_iff.mp he
  have hs : ∑ i, A.eigenvalues i = 0 := by
    simpa [Matrix.trace,SimpleGraph.adjMatrix_apply] using A.trace_eq_sum_eigenvalues.symm
  by_contra! h
  change A.eigenvalues₀ j < 0 at h
  have hz : (e.symm w).val = 0 := by
    by_contra hb
    have ht : j ≤ e.symm w := by show 1 ≤ (e.symm w).val; omega
    exact (A.eigenvalues₀_antitone ht).trans_lt h |>.ne hw
  have hneg : ∑ i, A.eigenvalues i < 0 := by
    refine sum_neg' (fun i _ ↦ ?_) ⟨e j,mem_univ _,?_⟩
    · rw [← hw]
      apply A.eigenvalues₀_antitone (show e.symm w ≤ e.symm i from ?_)
      exact Fin.mk_le_mk.mpr (by simp [hz])
    · change A.eigenvalues₀ (e.symm (e j)) < 0
      rwa [e.symm_apply_apply]
  exact hneg.ne hs

#print axioms large_nonstar
end
end RandicGap.Removal
