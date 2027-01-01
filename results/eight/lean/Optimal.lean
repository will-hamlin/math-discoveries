import Markers
import Rotation
import Transpose

/-!
Sharp period bound when the two extrema of the exclusion band are given.
The forcing period may vary. Every allowed multiplier divides a required
return length in a constructed example. At the maximum this forces equality.
-/
namespace Mex
open Finset
open scoped Classical
noncomputable section
variable {z w m p k L b d : ℕ} {S : Finset ℕ}

def sharp (m z : ℕ) := Nat.findGreatest (Factor m z) (m^m)

theorem factor_bound (pos : 0 < m) (h : Factor m z k) :
    k ≤ m^m := by
  rcases h with rfl | ⟨T,t,rfl⟩
  · simpa using (Nat.pow_le_pow_right pos (show 1 ≤ _ from pos))
  have dvd : T.lcm id ∣ ∏ i ∈ T, i :=
    Finset.lcm_dvd (fun i hi => dvd_prod_of_mem (fun j => j) hi)
  have count : T.card ≤ m := t.2.1.trans ((min_le_right _ _).trans (Nat.sub_le _ _))
  have small : ∀ i ∈ T, i ≤ m := fun _ hi =>
    (single_le_sum (f := fun i => i) (fun _ _ => Nat.zero_le _) hi).trans t.2.2.le
  exact (Nat.le_of_dvd (prod_pos t.1) dvd).trans
    ((prod_le_pow_card T (fun i => i) m small).trans
      (Nat.pow_le_pow_right pos count))

theorem max_factor (pos : 0 < m) (h : Factor m z k) : k ≤ sharp m z :=
  Nat.le_findGreatest (factor_bound pos h) h

theorem chosen (m z : ℕ) : Factor m z (sharp m z) := by
  have b : m ≤ m^m := by
    by_cases pos : 0 < m
    · exact factor_bound pos (show Factor m z m from .inl rfl)
    · have : m = 0 := by omega
      omega
  exact Nat.findGreatest_spec b (show Factor m z m from .inl rfl)

theorem strip (fit : Fits m z S) :
    Fits m z (S.erase 1) ∧ (∀ i ∈ S.erase 1, 2 ≤ i) ∧
      S.lcm id = (S.erase 1).lcm id := by
  have sub := erase_subset 1 S
  have pos : ∀ i ∈ S.erase 1, 0 < i := fun i hi => fit.1 _ (sub hi)
  refine ⟨⟨pos,(card_le_card sub).trans fit.2.1,
    lt_of_le_of_lt (sum_le_sum_of_subset sub) fit.2.2⟩,?_,?_⟩
  · intro i hi
    have := pos i hi
    have := (mem_erase.mp hi).1
    omega
  apply Nat.dvd_antisymm
  · apply Finset.lcm_dvd
    intro i h
    by_cases e : i = 1
    · subst i; exact one_dvd _
    exact Finset.dvd_lcm (mem_erase.mpr ⟨e,h⟩)
  · exact Finset.lcm_dvd (fun _ h => Finset.dvd_lcm (sub h))

def Attains (z w k : ℕ) :=
  ∃ (p L : ℕ) (a : Nim z w p L), a.exactBand ∧
    ∀ b d, a.additive b d → k*p ∣ d

theorem reverse (h : Attains w z k) : Attains z w k := by
  obtain ⟨p,L,a,hb,r⟩ := h
  exact ⟨p,a.start,a.transpose,a.transpose_band hb,
    fun b d h => r _ _ (a.pull_back h)⟩

theorem simple (pz : 0 < z) (pw : 0 < w) : Attains z w (z+w) := by
  refine ⟨1,0,Rotation.game pz pw,Rotation.exact pz pw,?_⟩
  intro b d h
  rw [Nat.mul_one]
  exact Rotation.mandatory pz pw h

theorem realize (pz : 0 < z) (pw : 0 < w) (small : z ≤ w)
    (fit : Fits (z+w) z S) (ne : S.Nonempty) (long : ∀ i ∈ S, 2 ≤ i) :
    Attains z w (S.lcm id) := by
  have a := fit.2.2
  have c := fit.2.1
  have cost : 2*S.card ≤ ∑ i ∈ S, i := by
    have t := sum_le_sum (s := S) (f := fun _ => 2) (g := fun i => i) long
    simpa [Nat.mul_comm] using t
  let p := z+w-1
  have le : z+S.card ≤ p := by unfold p;omega
  have e : z+w=p+1 := by unfold p;omega
  obtain ⟨plan⟩ := Plan.build (p := p) (z := z) long (by omega) (by omega) le
  exact ⟨p,z,plan.game pz pw e,plan.tight pz pw e ne,
    fun _ _ h => plan.mandatory (by omega) ne h⟩

theorem attain (pz : 0 < z) (pw : 0 < w) (h : Factor (z+w) z k) : Attains z w k := by
  rcases h with rfl | ⟨S,fit,rfl⟩
  · exact simple pz pw
  obtain ⟨t,long,e⟩ := strip fit
  rw [e]
  rcases (S.erase 1).eq_empty_or_nonempty with h | h
  · rw [h]
    exact ⟨1,0,Rotation.game pz pw,Rotation.exact pz pw,fun _ _ _ => by simp⟩
  rcases le_total z w with a | a
  · exact realize pz pw a t h long
  have v : Fits (w+z) w (S.erase 1) := by
    obtain ⟨l,c,r⟩ := t
    exact ⟨l,by omega,by omega⟩
  exact reverse (realize pw pz a v h long)

namespace Nim

def input (a : Nim z w p L) (d : ℕ) :=
  ∀ n x, a.ban (n+d) x ↔ a.ban n x

def use_period (a : Nim z w p L) (hd : 0 < d) (h : a.input d) : Nim z w d L :=
  {a with pos := hd, cycle := h}

theorem upper (a : Nim z w p L) :
    ∃ b ≤ a.start+(z+w)^5*p, ∃ d, 0 < d ∧ d ≤ sharp (z+w) z*p ∧ a.additive b d := by
  obtain ⟨b,le,k,pk,f,h⟩ := a.corrected
  exact ⟨b,le,_,Nat.mul_pos pk a.pos,Nat.mul_le_mul_right _ (max_factor
    (Nat.add_pos_left a.low _) f),h⟩

end Nim

theorem optimal (pz : 0 < z) (pw : 0 < w) :
    ∃ (p L : ℕ) (a : Nim z w p L), a.exactBand ∧
      (∀ d, 0 < d → a.input d → p ≤ d) ∧
      (∃ b ≤ a.start+(z+w)^5*p, a.additive b (sharp (z+w) z*p)) ∧
      ∀ b d, a.additive b d → sharp (z+w) z*p ∣ d := by
  obtain ⟨p,L,a,hb,lower⟩ := attain pz pw (chosen (z+w) z)
  refine ⟨p,L,a,hb,?_,?_,lower⟩
  · intro d hd h
    obtain ⟨b,_,k,hk,le,e⟩ := (a.use_period hd h).upper
    have v := (Nat.le_of_dvd hk (lower _ _ e)).trans le
    exact Nat.le_of_mul_le_mul_left v (factor_pos (by omega) (chosen _ _))
  · obtain ⟨b,le,d,hd,up,h⟩ := a.upper
    have eq := Nat.le_antisymm up (Nat.le_of_dvd hd (lower _ _ h))
    exact ⟨b,le,eq ▸ h⟩

end
end Mex
