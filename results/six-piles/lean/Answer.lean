import Local
import Game

namespace Six

theorem recursion (a b c d h : Nat) (r : rem3 a b d h ≠ 2) :
    rule a b c d h = true ↔
    ¬ ∃ p ∈ picks, allowed a b c d h p ∧ next a b c d h p = true := by
  have hx := local_rule a b c d h
  simp only [check, Bool.or_eq_true, beq_iff_eq] at hx
  rw [hx.resolve_left r]
  simp only [Bool.not_eq_true', ← Bool.not_eq_true, List.any_eq_true, win,
    Bool.and_eq_true, decide_eq_true_eq]

theorem formula (a b c d h : Nat) (r : rem3 a b d h ≠ 2) :
    losing (board a b c d h) ↔ rule a b c d h = true := by
  induction eq : total (board a b c d h) using Nat.strongRecOn generalizing a b c d h with
  | ind n ih =>
    have follower {p : Pick} (hp : p ∈ picks) (ok : allowed a b c d h p) :
        losing (after a b c d h p) ↔ next a b c d h p = true := by
      have ht := (move (mem_picks.mp hp) ok).2.2.2.2.2.2.2.2
      rw [← residue a b c d h] at r
      unfold after at ht ⊢
      unfold next
      apply ih _ _ _ _ _ _ _ _ rfl
      · omega
      · rw [← residue _ _ (c+p.j-p.k)]
        omega
    rw [losing,recursion a b c d h r]
    constructor
    · rintro loss ⟨p,hm,ok,hp⟩
      exact loss _ (move (mem_picks.mp hm) ok) ((follower hm ok).mpr hp)
    · intro no y t hy
      obtain ⟨p,hm,ok,rfl⟩ := complete t
      exact no ⟨p,hm,ok,(follower hm ok).mp hy⟩

/-- The decision for arbitrary ordered piles, after stripping the common height. -/
def forecast (x : Board) : Bool :=
  rule (x.a-x.w) (x.b-x.a) (x.c-x.b) (x.d-x.c) (x.e-x.d)

theorem winner (x : Board) (s : sorted x) (r : total x % 3 ≠ 2) :
    losing x ↔ forecast x = true := by
  have e : raised x.w (board (x.a-x.w) (x.b-x.a) (x.c-x.b) (x.d-x.c) (x.e-x.d)) = x := by
    cases x
    simp only [raised,board,Board.mk.injEq,sorted] at *
    omega
  unfold forecast
  refine (Iff.trans (iff_of_eq (congrArg losing e.symm)) ((raise_all _ _).trans (formula _ _ _ _ _ ?_)))
  rw [← residue _ _ (x.c-x.b)]
  have ht := congrArg total e
  simp only [total,raised] at ht
  unfold total at r ⊢
  omega

theorem increment (a b c d h : Nat) :
    rule a b (c+2) d h = rule a b c d h := by
  have p : (c+2)%2 = c%2 := by omega
  have q : (a+(c+2))%2 = (a+c)%2 := by omega
  unfold rule
  rw [p,q]

theorem answer : Conjecture := by
  intro x s r
  have sy : sorted (shift x) := by
    simp only [sorted,shift] at *
    omega
  have total_y : total (shift x) = total x + 6 := by
    simp only [total,shift]
    omega
  rw [winner x s (by omega), winner _ sy (by omega)]
  simp only [forecast,shift]
  unfold sorted at s
  rw [show x.c+2-x.b = x.c-x.b+2 by omega,
      show x.d+2-(x.c+2) = x.d-x.c by omega,
      show x.e+2-(x.d+2) = x.e-x.d by omega,increment]

end Six
