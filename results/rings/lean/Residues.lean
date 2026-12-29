import Small

/-! Translate the short answer words into ordinary residues. -/
namespace Rings.Packed
open Rooms

private theorem with_residues {m p w : Nat} (g : check m p w = true) (hp : 2 ≤ p)
    (xs : List Nat)
    (h : ∀ i : Fin p, bit w ((i.val + (p-2)) % p) ↔ i.val ∈ xs)
    (n : Nat) (hn : 0 < n) :
    First (ring n) m ↔ n % p ∈ xs := by
  rw [(checked g).2.2 n hn,show n+p-2=n+(p-2) by omega]
  have e : (n+(p-2))%p=(n%p+(p-2))%p := (Nat.mod_add_mod ..).symm
  rw [e]
  exact h ⟨_,Nat.mod_lt n (by omega)⟩

theorem residues1 (n : Nat) (hn : 0 < n) :
    First (ring n) 1 ↔ n % 3 ∈ [1] :=
  with_residues ring1 (by decide) _ (by decide) n hn

theorem residues2 (n : Nat) (hn : 0 < n) :
    First (ring n) 2 ↔ n % 10 ∈ [2,5,8] :=
  with_residues ring2 (by decide) _ (by decide) n hn

theorem residues3 (n : Nat) (hn : 0 < n) :
    First (ring n) 3 ↔ n % 22 ∈ [3,4,7,11,13,17,20] :=
  with_residues ring3 (by decide) _ (by decide) n hn

theorem residues4 (n : Nat) (hn : 0 < n) :
    First (ring n) 4 ↔ n % 46 ∈ [6,8,13,14,16,25,27,31,35,41,44] :=
  with_residues ring4 (by decide) _ (by decide) n hn

theorem residues5 (n : Nat) (hn : 0 < n) :
    First (ring n) 5 ↔ n % 31 ∈ [7,10,17,19,26,29] :=
  with_residues ring5 (by decide) _ (by decide) n hn

#print axioms residues4
#print axioms residues5
end Rings.Packed
