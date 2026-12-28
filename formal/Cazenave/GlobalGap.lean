import Cazenave.TailQuestion
import Cazenave.Blocks
import Cazenave.Trace
import Cazenave.Connectivity

/-! The lower bound and exact equality case. Equality in the volume
bound forces every vertex to have degree one less than the order. -/
namespace CliqueTails
open SimpleGraph Real Finset RandicGap RandicGap.Removal DiameterQuestion TailQuestion
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
  {G : SimpleGraph V} [DecidableRel G.Adj]

theorem radius_pos (hc : G.Connected) : 0 < rho G := by
  let one := fun _ : V ↦ (1:ℝ)
  have h := BridgeRadius.top_rayleigh G one
  have hf : form G univ one one = volume G univ := by
    simp [one,form,row,volume,deg]
  have hp : 0 < volume G univ := by
    refine sum_pos (fun v hv ↦ ?_) univ_nonempty
    rw [DiameterGap.univ_degree]
    exact_mod_cast hc.preconnected.degree_pos_of_nontrivial v
  rw [hf] at h
  exact pos_of_mul_pos_left (hp.trans_le h) (sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem volume_lower (hc : G.Connected) :
    rho G ^ 2 + ((Fintype.card V:ℝ)-1) ≤ volume G univ := by
  let A := G.isHermitian_adjMatrix ℝ
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin _)
  let i := e ⟨0,Fintype.card_pos⟩
  let f := (A.eigenvectorBasis i).ofLp
  have hn : ∑ v, (f v)^2 = 1 := by
    have ht := A.eigenvectorBasis.inner_eq_ite i i
    rw [PiLp.inner_apply] at ht
    simpa [f,sq,RCLike.inner_apply] using ht
  have eq : A.eigenvalues i = rho G := by
    change A.eigenvalues₀ (e.symm (e _)) = _
    rw [e.symm_apply_apply]
    rfl
  have hr : form G univ f f = rho G := by
    calc
      _ = ∑ v, rho G * (f v)^2 := by
        refine sum_congr rfl fun v _ ↦ ?_
        rw [full_row,show (G.adjMatrix ℝ).mulVec f = rho G • f by
          rw [← eq]; exact A.mulVec_eigenvectorBasis i, Pi.smul_apply,smul_eq_mul]
        ring
      _ = _ := by rw [← mul_sum,hn,mul_one]
  have ht := rayleigh G univ f
  rw [hn,mul_one,hr] at ht
  have hsq := (Real.le_sqrt (radius_pos hc).le (budget_pos G univ).le).mp ht
  have ha : active G univ = univ := by
    apply eq_univ_iff_forall.mpr
    intro v
    refine mem_active.mpr ⟨mem_univ _,?_⟩
    rw [DiameterGap.univ_degree]
    exact_mod_cast hc.preconnected.degree_pos_of_nontrivial v
  rw [budget,ha,card_univ] at hsq
  linarith only [hsq]

omit [DecidableRel G.Adj] [DecidableEq V] [Nontrivial V] in
theorem volume_limit (G : SimpleGraph V) :
    volume G univ ≤ Fintype.card V * ((Fintype.card V:ℝ)-1) := by
  have h : ∀ v ∈ (univ : Finset V), deg G univ v ≤ (Fintype.card V:ℝ)-1 := by
    intro v hv
    simpa only [card_univ] using deg_le (G:=G) hv
  simpa [volume,mul_sub] using sum_le_sum h

omit [DecidableRel G.Adj] in
theorem full_of_volume (he : volume G univ = Fintype.card V * ((Fintype.card V:ℝ)-1)) :
    G = ⊤ := by
  have h : ∀ v ∈ (univ : Finset V), deg G univ v ≤ (Fintype.card V:ℝ)-1 := by
    intro v hv
    simpa only [card_univ] using deg_le (G:=G) hv
  have hall := (sum_eq_sum_iff_of_le h).mp (by simpa [volume,mul_sub] using he)
  ext v u
  rw [top_adj]
  refine ⟨fun huv ↦ huv.ne,fun hne ↦ ?_⟩
  have eq : nbr G univ v = univ.erase v := by
    refine eq_of_subset_of_card_le (fun w hw ↦ ?_) ?_
    · exact mem_erase.mpr ⟨(mem_nbr.mp hw).2.ne.symm,mem_univ _⟩
    have hh := hall v (mem_univ _)
    rw [deg] at hh
    rw [card_erase_of_mem (mem_univ _),card_univ]
    have hcast : (((Fintype.card V)-1:ℕ):ℝ) ≤ (nbr G univ v).card := by
      rw [Nat.cast_sub (le_of_lt Fintype.one_lt_card),Nat.cast_one,hh]
    exact_mod_cast hcast
  exact (mem_nbr.mp (show u ∈ nbr G univ v from eq.symm ▸ mem_erase.mpr ⟨hne.symm,mem_univ _⟩)).2

theorem sharp (hc : G.Connected) : 1 ≤ gap G ∧ (gap G = 1 ↔ G = ⊤) := by
  have h1 := volume_lower hc
  have h2 := volume_limit G
  have hp := radius_pos hc
  have hn : 1 < (Fintype.card V:ℝ) := by exact_mod_cast (Fintype.one_lt_card (α:=V))
  have h3 : rho G ≤ (Fintype.card V:ℝ)-1 := by
    nlinarith only [h1,h2,hn,hp]
  have h4 := edge_bound (by rw [card_univ]; exact Fintype.one_lt_card)
      (linked hc) hp (BridgeRadius.top_rayleigh G)
  rw [← DiameterGap.index_eq_randic] at h4
  have h5 : (Fintype.card V:ℝ)-1 ≤ rho G * gap G := by
    unfold gap
    linarith only [h1,h4]
  have hg : 1 ≤ gap G := by
    apply le_of_mul_le_mul_left _ hp
    rw [mul_one]
    exact h3.trans h5
  refine ⟨hg,fun he ↦ ?_,fun he ↦ ?_⟩
  · rw [he,mul_one] at h5
    rw [le_antisymm h3 h5] at h1
    exact full_of_volume (le_antisymm h2 (by linarith only [h1]))
  · have hK : Dense G univ := by
      intro u _ v _ h
      rw [he,top_adj]
      exact h
    have hb := clique_lower hK univ_nonempty
    rw [card_univ] at hb
    apply le_antisymm _ hg
    unfold gap
    linarith only [BridgeRadius.index_upper G,hb]

theorem all_lower : Lower := by
  intro W t e h H a hc
  exact sharp hc

#print axioms volume_lower
#print axioms sharp
#print axioms all_lower
end
end CliqueTails
