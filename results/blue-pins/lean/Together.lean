import Count
namespace BluePins
open Board

/-- Multiple rows, with lengths given in whole blocks of 120 pins. -/
def rows : List Nat → Board
  | [] => heap 0
  | m :: ms => pair (row .painted (120*m)) (rows ms)

def nim : List Nat → Nat
  | [] => 0
  | m :: ms => m ^^^ nim ms

theorem times_eight (x y : Nat) : ((8*x) ^^^ (8*y)) = 8*(x ^^^ y) := by
  have a : (8*x ^^^ 8*y)/8=8*x/8 ^^^ 8*y/8 := @Nat.xor_div_two_pow (8*x) (8*y) 3
  have b : (8*x ^^^ 8*y)%8=8*x%8 ^^^ 8*y%8 := @Nat.xor_mod_two_pow (8*x) (8*y) 3
  rw [show 8*x/8=x by omega,show 8*y/8=y by omega] at a
  rw [show 8*x%8=0 by omega,show 8*y%8=0 by omega,Nat.xor_zero] at b
  omega

theorem together (ms : List Nat) : score (rows ms) = 8*nim ms := by
  induction ms with
  | nil => rfl
  | cons m ms ih => rw [rows,score,score,blocks,ih,times_eight,nim]

theorem as_nim (ms : List Nat) : Loss (rows ms) ↔ nim ms=0 := by
  rw [zero_iff,together]
  omega

theorem cancel (x y : Nat) : (x ^^^ y)=0 ↔ x=y := by
  constructor
  · intro e
    have h := congrArg (fun t => t ^^^ y) e
    simpa only [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero,Nat.zero_xor] using h
  · rintro rfl
    exact Nat.xor_self _

/-- Pick a row. If it has a winning move, it has exactly one.
The other rows determine the index of its winning block. -/
theorem opening_rule {m i d : Nat} (h : Legal m i d) (ms : List Nat) :
    Loss (pair (pair (row .painted i) (row .path (120*m-i-d))) (rows ms)) ↔
    i=120*nim ms+30 ∧ d=2 ∧ nim ms<m := by
  obtain ⟨a,b,c⟩ := h
  rw [zero_iff,score,together,cancel,score,score,score]
  exact target a b (by omega) _

theorem two {m k i d : Nat} (h : Legal m i d) :
    Loss (pair (pair (row .painted i) (row .path (120*m-i-d)))
      (row .painted (120*k))) ↔ i=120*k+30 ∧ d=2 ∧ k<m := by
  obtain ⟨a,b,c⟩ := h
  rw [zero_iff,score,score,score,score,score,blocks,cancel]
  exact target a b (by omega) _

theorem third : ¬Loss (rows [1,2]) ∧ Loss (rows [1,2,3]) := by
  rw [as_nim,as_nim]
  decide

end BluePins
