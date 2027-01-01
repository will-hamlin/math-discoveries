import Eight
import Optimal

/-! For the specific band in the counterexample the true multiplier is 60. -/
namespace Mex.Eight
open Finset
open scoped Classical

private theorem peel {S : Finset ℕ} {k : ℕ} (h : S.card ≤ k+1) :
    ∃ (x : ℕ) (T : Finset ℕ), T.card ≤ k ∧ (∑ i ∈ S, i) = x+(∑ i ∈ T, i) ∧
      ∀ i ∈ S, i=x ∨ i ∈ T := by
  rcases S.eq_empty_or_nonempty with e | ⟨x,hx⟩
  · subst S
    exact ⟨0,∅,by simp⟩
  refine ⟨x,S.erase x,?_,?_,?_⟩
  · have := card_erase_add_one hx
    omega
  · rw [Nat.add_comm,sum_erase_add _ _ hx]
  · intro i hi
    by_cases e : i=x
    · exact .inl e
    exact .inr (mem_erase.mpr ⟨e,hi⟩)

theorem within {k : ℕ} (h : Factor 14 3 k) : k ≤ 60 := by
  rcases h with rfl | ⟨S,fit,rfl⟩
  · decide
  obtain ⟨x,T,hT,bx,tx⟩ := peel (k := 2) (show S.card ≤ 3 from fit.2.1)
  obtain ⟨y,U,hU,byy,ty⟩ := peel (k := 1) hT
  obtain ⟨z,V,hV,bz,tz⟩ := peel (k := 0) hU
  have e : V = ∅ := card_eq_zero.mp (by omega)
  have dv : S.lcm id ∣ score x y z := by
    apply Finset.lcm_dvd
    intro i hi
    have l := fit.1 i hi
    change i ∣ Nat.lcm (Nat.lcm _ _) _
    rcases tx i hi with eq | jt
    · exact dvd_trans (dvd_trans (dvd_of_eq (by omega : i=max 1 x)) (Nat.dvd_lcm_left _ _))
        (Nat.dvd_lcm_left _ _)
    rcases ty i jt with eq | ju
    · exact dvd_trans (dvd_trans (dvd_of_eq (by omega : i=max 1 y)) (Nat.dvd_lcm_right _ _))
        (Nat.dvd_lcm_left _ _)
    rcases tz i ju with eq | jv
    · exact dvd_trans (dvd_of_eq (by omega : i=max 1 z)) (Nat.dvd_lcm_right _ _)
    rw [e] at jv
    exact False.elim (notMem_empty _ jv)
  have pos : 0 < score x y z := Nat.lcm_pos (Nat.lcm_pos (by omega) (by omega)) (by omega)
  have le := fit.2.2
  exact (Nat.le_of_dvd pos dv).trans (three_parts _ _ _ (by omega))

theorem sixty : sharp 14 3 = 60 := by
  have h : Factor 14 3 60 := by
    right
    refine ⟨{3,4,5},?_,?_⟩
    · unfold Fits
      simp
    · simp [Finset.lcm_insert,lcm_eq_nat_lcm]
      decide
  exact le_antisymm (within (chosen _ _)) (max_factor (by decide) h)

/-- The concrete rule also fits the universal definition without a seed. -/
def exampleGame : Nim 3 11 8 0 where
  val := G
  ban := banned
  low := by decide
  high := by decide
  pos := by decide
  cycle := forces_eight
  limits _ _ h := by obtain ⟨l,r⟩ := extreme _ _ h;omega
  unique := fun i j h => by rw [← left i,h,left]
  legal i _ := (mex i).2.1
  greedy i _ y lt empty := by
    rcases (mex i).2.2 y lt with h | ⟨j,b,e⟩
    · exact h
    exact False.elim (empty j b e)

theorem reaches : exampleGame.exactBand ∧ (∀ p > 0, exampleGame.input p → 8 ≤ p) ∧
    exampleGame.additive 0 (sharp 14 3 * 8) ∧
    ∀ b d, exampleGame.additive b d → sharp 14 3 * 8 ∣ d := by
  rw [sixty]
  refine ⟨⟨⟨1,extremes.1⟩,⟨1,extremes.2⟩⟩,?_,period,?_⟩
  · intro p hp h
    have := forces_only (p := p) h
    omega
  · intro b d h
    exact Nat.dvd_of_mod_eq_zero (least (a := b) (k := d) h)

end Mex.Eight
