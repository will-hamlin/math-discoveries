import Grid

/-! Two equal stars, with a five-edge chain added at just one center. -/
namespace Spokes.Star
open StarKayles
open Board
set_option maxHeartbeats 0
set_option maxRecDepth 32768

def bonus (s : Nat) : Nat :=
  if s%4=2 then 0 else if s%4=1 then 2 else if 8≤s then 5
  else if s%4=0 then 4 else 2

def short (s n : Nat) : Nat :=
  match n with
  | 0 => s
  | 1 => s+1
  | 2 => s+2
  | 3 => if s=1 then 1 else s+3
  | 4 => if s=0 then 1 else if s=1 then 4 else if s=4 then 5 else s+4
  | _ => s+bonus s

theorem prefix_ok : Grid short 32 5 := by decide +kernel

theorem cache : Cache 5 1 1 :=
  cache_ok prefix_ok (by decide) (by decide +kernel)

theorem shift {s : Nat} (h : 16≤s) {n : Nat} (e : n≤5) :
    grundy (s+16) n=grundy s n+16 := lift_star cache h e

theorem short_shift (s n : Nat) (hs : 16≤s) (hn : n≤5) :
    short (s+16) n=short s n+16 := by
  have e : bonus (s+16)=bonus s := by
    simp only [bonus,show (s+16)%4=s%4 by omega,if_pos (by omega : 8≤s+16),
      if_pos (by omega : 8≤s)]
  have cases : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [short,e] <;>
    repeat' first | omega | split

theorem short_all (s : Nat) {n : Nat} (hn : n≤5) : grundy s n=short s n := by
  induction s using Nat.strongRecOn with
  | ind s ih =>
    by_cases l : s<32
    · exact grid_ok prefix_ok l hn
    · have h := shift (s:=s-16) (by omega) hn
      rw [ih (s-16) (by omega),←short_shift (s-16) n (by omega) hn,
        show s-16+16=s by omega] at h
      exact h

theorem five (s : Nat) : grundy s 5=s+bonus s := short_all s (by decide : 5≤5)

theorem two (s : Nat) : grundy s 2=s+2 := short_all s (by decide : 2≤5)

theorem invisible (s : Nat) : grundy s 5=s ↔ s%4=2 := by
  rw [five]
  unfold bonus
  repeat' first | omega | split

def twins (s : Nat) := pair (star s 5) (star s 0)

theorem cancel (x y : Nat) : (x ^^^ y)=0 ↔ x=y := by
  constructor
  · intro e
    have h := congrArg (fun t => t ^^^ y) e
    simpa only [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero,Nat.zero_xor] using h
  · rintro rfl
    exact Nat.xor_self _

theorem pair_match (s n t : Nat) :
    Loss (pair (star s n) (star t 0)) ↔ grundy s n=t := by
  have u : Small s (pair (star s n) (star t 0)) :=
    ⟨.inl (Nat.le_refl _),.inr rfl⟩
  rw [zero_iff (actual s) u,score,score,score,grundy_center,cancel]

theorem puzzle (s : Nat) : Loss (twins s) ↔ s%4=2 := by
  rw [twins,pair_match,invisible]

end Spokes.Star
