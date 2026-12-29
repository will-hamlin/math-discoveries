import Data

/-! A loss for the player going first. The empty board is included. -/
namespace StarKayles
open Board

def exception (s n : Nat) : Prop :=
  (s=0 ∧ n=0) ∨
  (s=2 ∧ (n=7 ∨ n=10 ∨ n=19 ∨ n=31)) ∨
  (s=3 ∧ (n=6 ∨ n=18 ∨ n=22 ∨ n=30)) ∨
  (s=4 ∧ (n=12 ∨ n=16 ∨ n=24 ∨ n=29 ∨ n=36)) ∨
  (s=5 ∧ (n=23 ∨ n=28 ∨ n=35)) ∨
  (s=6 ∧ (n=34 ∨ n=43 ∨ n=46 ∨ (70≤n ∧ n%12=10)))

instance (s n : Nat) : Decidable (exception s n) := by
  unfold exception
  infer_instance

set_option maxHeartbeats 0

theorem low : ∀ s : Fin 8, ∀ n : Fin 298,
    value s.val n.val=0 ↔ exception s.val n.val := by decide +kernel

theorem zeros {s : Nat} (hs : s≤7) (n : Nat) : value s n=0 ↔ exception s n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n<298
    · exact low ⟨s,by omega⟩ ⟨n,hn⟩
    obtain ⟨i,rfl⟩ : ∃ i, n=i+12 := ⟨n-12,by omega⟩
    rw [after s i (by omega),ih i (by omega)]
    unfold exception
    omega

theorem limit : ∀ n : Fin 83, value 0 n.val ≤ 8 := by decide +kernel

theorem path_bound (n : Nat) : value 0 n ≤ 8 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n<83
    · exact limit ⟨n,hn⟩
    obtain ⟨i,rfl⟩ : ∃ i, n=i+12 := ⟨n-12,by omega⟩
    rw [path_period i (by omega)]
    exact ih i (by omega)

/-- When there are at least eight spokes and a nonempty tail, remove
the first tail edge and leave as many spokes as the detached value. -/
theorem balance (hc : Correct value 7) {s : Nat} (hs : 8≤s) (j : Nat) :
    ∃ b, Move (star s (j+1)) b ∧ Loss b := by
  refine ⟨_,.detach (Nat.le_trans (path_bound j) hs) rfl,?_⟩
  apply (zero_iff hc (by simp [Small])).mpr
  simp only [score,plain,Nat.xor_self]

theorem solve (hc : Correct value 7) (s n : Nat) :
    Loss (star s n) ↔ exception s n := by
  by_cases hs : s≤7
  · exact (zero_iff hc (show Small 7 (star s n) from .inl hs)).trans (zeros hs n)
  have ne : ¬exception s n := by unfold exception; omega
  refine iff_of_false ?_ ne
  cases n with
  | zero =>
    rw [zero_iff hc (show Small 7 (star s 0) from .inr rfl),score,plain]
    omega
  | succ n =>
    obtain ⟨b,t,h⟩ := balance hc (by omega : 8≤s) n
    rw [Loss]
    exact fun h' => h' b t h

end StarKayles
