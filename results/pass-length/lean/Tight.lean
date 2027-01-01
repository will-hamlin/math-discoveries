import Stairs

namespace Pass.Stairs
set_option maxHeartbeats 3000000

def ev (h n : Nat) : Nat :=
  if n<h then n+2 else if n%2=0 then n+h-1 else n+h

def od (h n : Nat) : Nat :=
  if n%2=0 then n+1 else if n<h then n+2 else n+h

def roofLen (h n : Nat) := if n≤h then n+3 else n+h+1

theorem ev_step (h n : Nat) (k : 2≤h) (l : h%2=0) :
    ev h (n+1)=better (ev h n) (better (od (h-1) n) (od (h-1) (n+1)))+1 := by
  rcases (show n%2=0 ∨ n%2=1 by omega) with w|w <;>
    rcases (show n+2<h ∨ n+2=h ∨ n+1=h ∨ h≤n by omega) with t|t|t|t <;>
    first | omega | (simp (disch := omega) only [ev,od,if_pos,if_neg,eo,oe,ee,oo] <;> omega)

theorem od_step (h n : Nat) (k : 3≤h) (l : h%2=1) :
    od h (n+1)=better (od h n) (better (better (ev (h-1) n) (ev (h-1) (n+1))) (n+1))+1 := by
  rcases (show n%2=0 ∨ n%2=1 by omega) with w|w <;>
    rcases (show n+2<h ∨ n+2=h ∨ n+1=h ∨ h≤n by omega) with t|t|t|t <;>
    first | omega | (simp (disch := omega) only [ev,od,if_pos,if_neg,eo,oe,ee,oo] <;> omega)

theorem roof_step (h n : Nat) (k : 2≤h) (l : h%2=0) :
    roofLen h (n+1)=better (roofLen h n) (ev h (n+1))+1 := by
  rcases (show n%2=0 ∨ n%2=1 by omega) with w|w <;>
    rcases (show n+1<h ∨ n+1=h ∨ n=h ∨ h<n by omega) with t|t|t|t <;>
    first | omega | (simp (disch := omega) only [ev,roofLen,if_pos,if_neg,eo,ee,oo] <;> omega)

theorem first_row (n : Nat) : L 1 n=n+1 := by
  induction n with
  | zero => exact early 1 rfl
  | succ n ih =>
    rw [first_rec,ih]
    rcases eq_or (n+1) (n+1) with w|w <;> rw [w]

theorem formula (h n : Nat) :
    (2≤h → h%2=0 → L h n=ev h n) ∧ (h%2=1 → L h n=od h n) := by
  induction h using Nat.strongRecOn generalizing n with
  | ind h ih =>
    constructor
    · intro a b
      have z (i : Nat) := (ih (h-1) (by omega) i).2 (by omega)
      induction n with
      | zero => rw [late h b a];simp [ev,show 0<h by omega]
      | succ i f => rw [even_rec h i a b,f,z i,z (i+1),ev_step h i a b]
    · intro b
      by_cases q : h=1
      · subst h;rw [first_row];unfold od;split <;> first | rfl | (split <;> omega)
      have a : 3≤h := by omega
      have z (i : Nat) := (ih (h-1) (by omega) i).1 (by omega) (by omega)
      induction n with
      | zero => rw [early h b];rfl
      | succ i f => rw [odd_rec h i a b,f,z i,z (i+1),od_step h i a b]

theorem roof_formula (h n : Nat) (a : 2≤h) (b : h%2=0) : R h n=roofLen h n := by
  induction n with
  | zero => rw [roof_zero,late h b a];simp [roofLen]
  | succ i ih => rw [roof_rec,ih,(formula h (i+1)).1 a b,roof_step h i a b]

theorem winner_tight (h : Nat) (g : 2≤h) :
    L h (h-2)%2 ≠ L h h%2 := by
  by_cases e : h%2=0
  · rw [(formula _ _).1 g e,(formula _ _).1 g e]
    unfold ev;repeat' first | omega | split
  · have f : h%2=1 := by omega
    rw [(formula _ _).2 f,(formula _ _).2 f]
    unfold od;repeat' first | omega | split

theorem length_tight (h : Nat) (g : 4≤h) :
    ∃ x,stairs.rank x=h ∧ stairs.D x (h+1)≠stairs.D x (h-1)+2 := by
  by_cases e : h%2=0
  · refine ⟨Node.row h,rfl,?_⟩
    change L h (h+1)≠L h (h-1)+2
    rw [(formula _ _).1 (by omega) e,(formula _ _).1 (by omega) e]
    unfold ev;repeat' first | omega | split
  · have f : (h-1)%2=0 := by omega
    refine ⟨Node.roof (h-1),show h-1+1=h by omega,?_⟩
    change R (h-1) (h+1)≠R (h-1) (h-1)+2
    rw [roof_formula _ _ (by omega) f,roof_formula _ _ (by omega) f]
    unfold roofLen;repeat' first | omega | split

end Pass.Stairs
