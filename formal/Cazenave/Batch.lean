import Cazenave.Sieve

/-! Separate kernel checks keep the reduction cache bounded. -/
namespace RandicGap.Removal.Sieve

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 0

private def batch (n : Nat) :=
  every (fun u => every (verify n (u+2)) (2^tri (n-1))) (n-2)

private theorem through_five : every batch 6 = true := by decide +kernel
private theorem six_two : every (verify 6 2) 1024 = true := by decide +kernel
private theorem six_three : every (verify 6 3) 1024 = true := by decide +kernel
private theorem six_four : every (verify 6 4) 1024 = true := by decide +kernel
private theorem six_five : every (verify 6 5) 1024 = true := by decide +kernel

theorem verified {n k g : Nat} (hn : n ≤ 6) (hk : 2 ≤ k) (hkn : k < n)
    (hg : g < 2^tri (n-1)) : verify n k g = true := by
  by_cases h : n < 6
  · have hb : batch n = true := every_spec.mp through_five n h
    have hu := every_spec.mp hb (k-2) (by omega)
    rw [Nat.sub_add_cancel hk] at hu
    exact every_spec.mp hu g hg
  have hn' : n=6 := by omega
  subst n
  have he : k=2 ∨ k=3 ∨ k=4 ∨ k=5 := by omega
  rcases he with rfl|rfl|rfl|rfl
  · exact every_spec.mp six_two g hg
  · exact every_spec.mp six_three g hg
  · exact every_spec.mp six_four g hg
  · exact every_spec.mp six_five g hg

#print axioms verified
end RandicGap.Removal.Sieve
