import Cazenave.Certificate
import Cazenave.Batch

/-! The complete square gap theorem with the exact equality condition. -/
namespace RandicGap.Removal
open SimpleGraph DiameterQuestion RankQuestion
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
  [DecidableRel G.Adj] [Nontrivial V]

open Sieve in
theorem small_nonstar (hc : G.Connected) (hs : ¬star G) (hn : Fintype.card V ≤ 6) :
    lhs G < (index G)^2 := by
  obtain ⟨u⟩ := (inferInstance : Nonempty V)
  obtain ⟨z,_,hz⟩ := high_outside G hc hs u
  obtain ⟨v,hv,hv'⟩ := high_outside G hc hs z
  let e₀ : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin _)
  obtain ⟨e,g,hg,he,hl⟩ := encode G e₀ z
  have hp (w : V) : 0 < G.degree w := hc.preconnected.degree_pos_of_nontrivial w
  have ha : valid (Fintype.card V) (G.degree z) g = true := by
    rw [valid,Bool.and_eq_true,every_spec,someAt_spec]
    constructor
    · intro i hi
      rw [decide_eq_true_iff,degree_eq G he (⟨i,hi⟩ : Fin _)]
      exact hp _
    · have ht : (e.symm v).val ≠ Fintype.card V - 1 := by
        intro ht
        exact hv ((e.apply_symm_apply v).symm.trans (hl _ ht))
      refine ⟨e.symm v,by omega,?_⟩
      rwa [decide_eq_true_iff,degree_eq G he (e.symm v),e.apply_symm_apply]
  obtain ⟨_,_,hb⟩ := exists_mark ha (verified hn hz (G.degree_lt_card_verts z) hg)
  rw [rank_form G hc]
  exact certificate G he hp hn hb

theorem answered : RankQuestion.Statement G := by
  by_cases h : 7 ≤ Fintype.card V
  · exact large_answer G h
  by_cases hs : star G
  · exact star_answer G hs
  intro hc
  have ht := small_nonstar G hc hs (by omega)
  exact ⟨ht.le,iff_of_false ht.ne (fun hbad ↦ hs hbad.2)⟩

#print axioms small_nonstar
#print axioms answered
end
end RandicGap.Removal
