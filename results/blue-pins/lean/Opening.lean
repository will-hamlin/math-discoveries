import Game
namespace BluePins
open Board

/-- Only the fourth blue pin followed by the next pin yields a
multiple of eight.  Offsets and the width minus one are zero-based. -/
def low (a : Fin 10) (u : Fin 2) : Nat :=
  base (pos a) ^^^ K (120-(pos a%120+1+u.val))

theorem endpoints : ∀ a : Fin 10, ∀ u : Fin 2, pos a%120≤36 ∧
    ((pos a%120=30 ∧ u.val=1 ∧ low a u=8*(pos a/120)) ∨
     ((pos a%120≠30 ∨ u.val≠1) ∧ low a u%8≠0)) := by decide +kernel

theorem target {i j d m : Nat} (hi : blue i) (hd : d=1 ∨ d=2)
    (len : i+j+d=120*m) (q : Nat) :
    (F i ^^^ K j)=8*q ↔ i=120*q+30 ∧ d=2 ∧ q<m := by
  obtain ⟨c,a,rfl⟩ := (blue_iff i).mp hi
  let u : Fin 2 := ⟨d-1,by omega⟩
  have hu : d=1+u.val := by simp only [u]; omega
  obtain ⟨small,step⟩ := endpoints a u
  have h : K j=K (120-(pos a%120+1+u.val)) := by
    apply StarKayles.Fixed.path_eq <;> omega
  rw [F_pos,translate _ _ _ (K_lt j),h]
  change 16*c+low a u=8*q ↔ _
  rcases step with left|right <;> omega

theorem only_cut {i j d m : Nat} (hi : blue i) (hd : d=1 ∨ d=2)
    (len : i+j+d=120*m) :
    Loss (pair (row .painted i) (row .path j)) ↔ i=30 ∧ d=2 := by
  rw [zero_iff]
  have t := target hi hd len 0
  change (F i ^^^ K j)=0 ↔ _
  omega

theorem unique_move {m : Nat} (h : 0<m) (b : Board) :
    (Move (row .painted (120*m)) b ∧ Loss b) ↔
      b=pair (row .painted 30) (row .path (120*m-32)) := by
  constructor
  · rintro ⟨t,u⟩
    cases t with
    | @cut _ _ i j d a hd len =>
      obtain ⟨x,y⟩ := (only_cut a hd len).mp u
      rw [x,show j=120*m-32 by omega]
  · rintro rfl
    have a : blue 30 := by decide
    have l : 30+(120*m-32)+2=120*m := by omega
    exact ⟨.cut a (.inr rfl) l,(only_cut a (.inr rfl) l).mpr ⟨rfl,rfl⟩⟩

end BluePins
