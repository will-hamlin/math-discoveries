import Pins

/-! Five allowed cuts per 120 pins. Pair two such blocks so the
predicted increase is 16, which commutes with XOR by ordinary Kayles. -/
namespace BluePins
open StarKayles

def blue (i : Nat) : Prop :=
  i%120=0 ∨ i%120=6 ∨ i%120=8 ∨ i%120=30 ∨ i%120=36

instance (i : Nat) : Decidable (blue i) := by unfold blue; infer_instance

def grows (n : Nat) : Prop := n%6=0 ∨ n%6=2

instance (n : Nat) : Decidable (grows n) := by unfold grows; infer_instance

def hole (n : Nat) := if grows n then 16 else if n%6=1 then 0 else 4

/-- Five-bit predictions for a pair of blocks, little endian. -/
def base (r : Nat) : Nat :=
  (0x21090040842400b2109002c842401021090040842401021090028842400a2109002c84240082109002c84238102108e02884234092108d02484238082108802c84238082108c02084228082108802084220031908800c64220082108802084220082108800884220021908808c05220000188800c642180821086008842140109085184001980000c6008c0019800000040800000820 >>> (5*r)) &&& 31

def F (n : Nat) : Nat :=
  if n<240 ∨ grows n then 16*(n/240) + base (n%240) else hole n

def pos (j : Fin 10) : Nat :=
  match j.val with
  | 0 => 0
  | 1 => 6
  | 2 => 8
  | 3 => 30
  | 4 => 36
  | 5 => 120
  | 6 => 126
  | 7 => 128
  | 8 => 150
  | _ => 156

theorem list_spec : ∀ r : Fin 240,
    blue r.val ↔ ∃ j : Fin 10, pos j=r.val := by decide +kernel

theorem color (j : Fin 10) : blue (pos j) ∧ pos j≤156 ∧ grows (pos j) ∧
    base (pos j)<16 := by
  revert j
  decide +kernel

theorem blue_iff (i : Nat) : blue i ↔ ∃ (c : Nat) (j : Fin 10), i=240*c+pos j := by
  constructor
  · intro h
    have u : blue (i%240) := by unfold blue at *; omega
    obtain ⟨j,t⟩ := (list_spec ⟨i%240,by omega⟩).mp u
    exact ⟨i/240,j,by change pos j=i%240 at t; omega⟩
  · rintro ⟨c,j,rfl⟩
    have u := (color j).1
    unfold blue at *
    omega

theorem F_pos (c : Nat) (j : Fin 10) :
    F (240*c+pos j) = 16*c + base (pos j) := by
  have u := (color j).2.1
  have v := (color j).2.2.1
  have w : grows (240*c+pos j) := by unfold grows at *; omega
  rw [F,if_pos (.inr w),show (240*c+pos j)/240=c by omega,
    show (240*c+pos j)%240=pos j by omega]

theorem fixed (r : Nat) (hr : ¬grows r) : hole r<16 := by
  rw [hole,if_neg hr]; split <;> decide

def recent (r z : Nat) : Prop :=
  ∃ j : Fin 10, ∃ d : Fin 2, pos j+1+d.val≤r ∧
    (base (pos j) ^^^ K (r-(pos j+1+d.val)))=z

def old (r z : Nat) : Prop :=
  ∃ j : Fin 10, ∃ d : Fin 2,
    (base (pos j) ^^^ K (240+r-(pos j+1+d.val)))=z

instance (r z : Nat) : Decidable (recent r z) := by unfold recent; infer_instance
instance (r z : Nat) : Decidable (old r z) := by unfold old; infer_instance

end BluePins
