import Wins

/-! A direct winning rule for every size, and the unique board after
the winning cut at twelve spokes per side. -/
namespace Spokes.Star
open StarKayles
open Board

def middle (s : Nat) := pair (pair (star s 2) (star 0 2)) (star s 0)
def rootCut (s : Nat) := pair (pair (star (s-1) 0) (star 0 4)) (star s 0)

theorem middle_works (s : Nat) (h : s%4=0) :
    Move (twins s) (middle s) ∧ Loss (middle s) := by
  have len : 2+2+1=5 := rfl
  exact ⟨.left (.cut (.inl rfl) len),
    (tail_win s (.inl rfl) len).mpr (.inl ⟨rfl,.inr ⟨rfl,by omega⟩⟩)⟩

theorem root_works (s : Nat) (h : s%2=1) :
    Move (twins s) (rootCut s) ∧ Loss (rootCut s) := by
  have l : s-1≤s := by omega
  exact ⟨.left (.detach l rfl),(detach_win l).mpr ⟨h,by omega⟩⟩

theorem twelve (b : Board) : (Move (twins 12) b ∧ Loss b) ↔ b=middle 12 := by
  constructor
  · rintro ⟨turn,lose⟩
    unfold twins at turn
    cases turn with
    | left choice =>
      cases choice with
      | spokes l =>
        have x := (spokes_win l).mp lose
        rw [show take 12=0 by decide] at x
        omega
      | @detach _ _ r j l e =>
        have u : j=4 := by omega
        subst j
        have x := (detach_win l).mp lose
        omega
      | @cut _ _ i j d w h =>
        have x := (tail_win 12 w h).mp lose
        unfold chain_win at x
        rw [show i=2 by omega,show j=2 by omega]
        rfl
    | right choice =>
      cases choice with
      | spokes l => exact False.elim (right_never l lose)
      | detach | cut => omega
  · rintro rfl
    exact middle_works 12 (by decide)

theorem dip : grundy 8 5=13 ∧ grundy 9 5=11 ∧ grundy 10 5=10 ∧ grundy 11 5=16 := by
  simp only [five]
  decide

theorem loss_pattern {a p : Nat} :
    (∀ s, a≤s → (Loss (twins (s+p)) ↔ Loss (twins s))) ↔ p%4=0 := by
  constructor
  · intro f
    have e := f (4*a+2) (by omega)
    rw [puzzle,puzzle] at e
    omega
  · intro h s u
    rw [puzzle,puzzle]
    omega

theorem least_five {a p : Nat} (hp : 0<p) :
    (∀ s, a≤s → grundy (s+p) 5=grundy s 5+p) ↔ 8≤a ∧ p%4=0 := by
  constructor
  · intro f
    have t : p%4=0 := by
      apply (loss_pattern (a:=a) (p:=p)).mp
      intro s l
      rw [twins,twins,pair_match,pair_match,f s l]
      omega
    refine ⟨?_,t⟩
    by_cases w : 8≤a
    · exact w
    · have u := f 7 (by omega)
      rw [five,five,show bonus 7=2 by decide,
        show bonus (7+p)=5 by unfold bonus; repeat' first | omega | split] at u
      omega
  · rintro ⟨a1,l⟩ s h
    simp only [five,bonus,show (s+p)%4=s%4 by omega,if_pos (by omega : 8≤s+p),
      if_pos (by omega : 8≤s)]
    omega

end Spokes.Star
