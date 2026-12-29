import Colors

/-! The two finite mex checks. Offsets in the same pair use the actual
short path. Offsets in any earlier pair use the periodic part of Kayles. -/
namespace BluePins
open StarKayles
set_option maxHeartbeats 0
set_option maxRecDepth 32768

theorem far_check : ∀ r : Fin 12,
    (hole r.val<16 → ¬old r.val (hole r.val)) ∧
    ∀ z : Fin 16, z.val<hole r.val → old r.val z.val := by decide +kernel

theorem near_check : ∀ r : Fin 240,
    base r.val≤16 ∧ ¬recent r.val (base r.val) ∧
    ∀ z : Fin 16, z.val<base r.val → recent r.val z.val := by decide +kernel

theorem base_mex {r : Nat} (hr : r<240) : Mex (recent r) (base r) := by
  have a := near_check ⟨r,hr⟩
  change base r≤16 ∧ ¬recent r (base r) ∧ _ at a
  refine ⟨a.2.1, fun z hz => ?_⟩
  exact a.2.2 ⟨z,by omega⟩ hz

theorem hole_mod (n : Nat) : hole (n%12)=hole n := by
  have a : n%12%6=n%6 := by omega
  simp only [hole,grows,a]

theorem far {n : Nat} : Mex (old (n%12)) (hole n) := by
  have a := far_check ⟨n%12,by omega⟩
  rw [←hole_mod n]
  have b : hole (n%12)≤16 := by unfold hole; split <;> (try split) <;> decide
  constructor
  · intro e
    obtain ⟨j,d,u⟩ := e
    have v := small (color j).2.2.2 (K_lt (240+n%12-(pos j+1+d.val)))
    rw [u] at v
    exact a.1 v ⟨j,d,u⟩
  · intro z h
    exact a.2 ⟨z,by omega⟩ h

end BluePins
