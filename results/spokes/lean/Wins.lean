import Five

/-! Every type of winning first move on the two stars. -/
namespace Spokes.Star
open StarKayles
open Board

theorem pieces (r n j s : Nat) :
    Loss (pair (pair (star r n) (star 0 j)) (star s 0)) ↔
      grundy r n=s ^^^ grundy 0 j := by
  have u : Small r (pair (pair (star r n) (star 0 j)) (star s 0)) :=
    ⟨⟨.inl (Nat.le_refl _),.inl (by omega)⟩,.inr rfl⟩
  rw [zero_iff (actual r) u,score,score,score,score,score,grundy_center,cancel]
  constructor
  · intro e
    rw [←e,Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]
  · intro e
    rw [e,Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]

theorem right_never {s t : Nat} (h : t<s) : ¬Loss (pair (star s 5) (star t 0)) := by
  rw [pair_match,five]
  omega

/-- If this number is positive, cutting just this many spokes on the
side with the tail wins. Every subset of that size works. -/
def take (s : Nat) : Nat :=
  if s=4 ∨ s=8 then 4 else
  if s%4=3 ∨ s=5 ∨ s=9 then 2 else
  if 13≤s ∧ s%4≤1 then 5 else 0

set_option maxHeartbeats 2000000 in
theorem spokes_win {s r : Nat} (l : r<s) :
    Loss (pair (star r 5) (star s 0)) ↔ r+take s=s := by
  rw [pair_match,five]
  unfold bonus take
  repeat' first | omega | split

theorem xor_four (s z : Nat) (hz : z<4) :
    s ^^^ z=s-s%4+(s%4 ^^^ z) := by
  have u : (s ^^^ z)/4=s/4 ^^^ z/4 := @Nat.xor_div_two_pow s z 2
  have v : (s ^^^ z)%4=s%4 ^^^ z%4 := @Nat.xor_mod_two_pow s z 2
  rw [Nat.div_eq_of_lt hz,Nat.xor_zero] at u
  rw [Nat.mod_eq_of_lt hz] at v
  omega

theorem ones (s : Nat) : s ^^^ 1=if s%2=0 then s+1 else s-1 := by
  rw [xor_four s 1 (by decide)]
  have h : s%4=0 ∨ s%4=1 ∨ s%4=2 ∨ s%4=3 := by omega
  rcases h with e|e|e|e <;> rw [e] <;> simp only [Nat.reduceXor] <;> split <;> omega

theorem twos (s : Nat) : s ^^^ 2=if s%4≤1 then s+2 else s-2 := by
  rw [xor_four s 2 (by decide)]
  have h : s%4=0 ∨ s%4=1 ∨ s%4=2 ∨ s%4=3 := by omega
  rcases h with e|e|e|e <;> rw [e] <;> simp only [Nat.reduceXor] <;> split <;> omega

theorem threes (s : Nat) : s ^^^ 3=s-s%4+(3-s%4) := by
  rw [xor_four s 3 (by decide)]
  have h : s%4=0 ∨ s%4=1 ∨ s%4=2 ∨ s%4=3 := by omega
  rcases h with e|e|e|e <;> rw [e] <;> rfl

theorem detach_win {r s : Nat} (h : r≤s) :
    Loss (pair (pair (star r 0) (star 0 4)) (star s 0)) ↔ s%2=1 ∧ r+1=s := by
  rw [pieces,grundy_center,show grundy 0 4=1 from short_all 0 (by decide : 4≤5),ones]
  split <;> omega

def chain_win (s i d : Nat) : Prop :=
  (d=1 ∧ ((i=1 ∧ s%4=1) ∨ (i=2 ∧ s%4≤1))) ∨ (d=2 ∧ i=3 ∧ s=1)

set_option maxHeartbeats 800000 in
theorem tail_win {i j d : Nat} (s : Nat) (w : d=1 ∨ d=2) (l : i+j+d=5) :
    Loss (pair (pair (star s i) (star 0 j)) (star s 0)) ↔ chain_win s i d := by
  rw [pieces,short_all s (by omega : i≤5),short_all 0 (by omega : j≤5)]
  unfold chain_win
  rcases w with rfl|rfl
  · have e : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
    rcases e with rfl|rfl|rfl|rfl|rfl
    · rw [show j=4 by omega]
      simp [short,ones]
      <;> repeat' first | omega | split
    · rw [show j=3 by omega]
      simp [short,threes]
      <;> repeat' first | omega | split
    · rw [show j=2 by omega]
      simp [short,twos]
      <;> repeat' first | omega | split
    · rw [show j=1 by omega]
      simp [short,ones]
      <;> repeat' first | omega | split
    · rw [show j=0 by omega]
      simp [short]
      <;> repeat' first | omega | split
  · have e : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
    rcases e with rfl|rfl|rfl|rfl
    · rw [show j=3 by omega]
      simp [short,threes]
      <;> repeat' first | omega | split
    · rw [show j=2 by omega]
      simp [short,twos]
      <;> repeat' first | omega | split
    · rw [show j=1 by omega]
      simp [short,ones]
      <;> repeat' first | omega | split
    · rw [show j=0 by omega]
      simp [short]
      <;> repeat' first | omega | split

end Spokes.Star
