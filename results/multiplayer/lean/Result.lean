import Seats
namespace Longest.Rules
open Move
variable {r : Rules} {p i j x y z : Int}

def multiplayerEnd (r : Rules) (p : Int) :=
  if 2 ≤ r.c ∧ p = r.c+2 then 2*r.third+2*r.base else r.third+r.span

theorem from_third (g : r.c+2 ≤ p) (l : r.third ≤ x) :
    r.Force p (row x 0 0 0) i ↔
    (i=r.c ∧ (x-r.third < r.base ∨ r.returns p (x-r.third))) ∨
      (i=r.c+1 ∧ r.base ≤ x-r.third ∧ x-r.third < r.span) := by
  have h := r.rates
  rw [long_block g l (by decide) (by omega),
    Int.zero_add, previous_mover g (by omega),next_mover g (by omega) (by decide) (by omega)]

theorem classification (g : r.c+2 ≤ p) (n : Nat) (lo : 0 ≤ i) (hi : i < p) :
    r.Force p (start n) i ↔
      if (n : Int) < r.third then behind p i ((n : Int)/r.base) = p-1 else
      (i=r.c ∧ ((n : Int)-r.third < r.base ∨ r.returns p ((n : Int)-r.third))) ∨
      (i=r.c+1 ∧ r.base ≤ (n : Int)-r.third ∧ (n : Int)-r.third < r.span) := by
  have h := r.rates
  rw [show start n = row n 0 0 0 by funext u;unfold start row dot;grind]
  split
  · exact under g (by omega) (by decide) (by omega) (by omega) lo hi
  · exact from_third g (by omega)

theorem no_seat (g : r.c+2 ≤ p) (n : Nat) (l : r.multiplayerEnd p ≤ (n : Int)) :
    ¬ r.Force p (start n) i := by
  have h := r.rates
  have t := r.size_facts
  have w := r.span_bounds
  intro u
  have a := u.index (by omega)
  have e := (classification g n a.1 a.2).mp u
  unfold multiplayerEnd at l
  unfold returns at e
  split at l <;> split at e <;> omega

theorem last_seat (g : r.c+2 ≤ p) :
    0 < r.multiplayerEnd p ∧
    ∃ i, r.Force p (start (r.multiplayerEnd p-1).toNat) i := by
  have h := r.rates
  have t := r.size_facts
  have w := r.span_bounds
  have pos : 0 < r.multiplayerEnd p := by unfold multiplayerEnd; split <;> omega
  have e : ((r.multiplayerEnd p-1).toNat : Int) = r.multiplayerEnd p-1 := by omega
  refine ⟨pos,?_⟩
  by_cases u : 2 ≤ r.c ∧ p = r.c+2
  · refine ⟨r.c,?_⟩
    rw [classification g _ (by omega) (by omega),e,multiplayerEnd,if_pos u,
      if_neg (by omega)]
    unfold returns
    omega
  by_cases s : r.span = r.base
  · refine ⟨r.c,?_⟩
    rw [classification g _ (by omega) (by omega),e,multiplayerEnd,if_neg u,
      if_neg (by omega)]
    omega
  · refine ⟨r.c+1,?_⟩
    rw [classification g _ (by omega) (by omega),e,multiplayerEnd,if_neg u,
      if_neg (by omega)]
    omega

theorem sharp_multiplayer (g : r.c+2 ≤ p) (N : Nat) :
    (∀ n : Nat, N ≤ n → ∀ i, ¬r.Force p (start n) i) ↔ r.multiplayerEnd p ≤ (N : Int) := by
  constructor
  · intro all
    obtain ⟨pos,i,u⟩ := last_seat g
    by_cases e : r.multiplayerEnd p ≤ (N : Int)
    · exact e
    exact False.elim (all _ (by omega) i u)
  · intro h n l i; exact no_seat g n (by omega)

end Longest.Rules
