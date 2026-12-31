import TailCarry
import TailBox
import Game

namespace Six.Tail

set_option maxHeartbeats 900000

theorem local_rule (a b c d h : Nat) (small : a ≤ 8) : ok a b c d h = true := by
  induction eq : b+c+d+h using Nat.strongRecOn generalizing b c d h with
  | ind n ih =>
    have use {B C D H : Nat} (r : Match a b c d h B C D H) (lt : B+C+D+H < n) :
        ok a b c d h = true :=
      (carry r).trans (ih _ lt B C D H rfl)
    by_cases hb : 16 < 2*a+b-d
    · simp [ok,hb]
    by_cases t : 4 ≤ c
    · apply use (B:=b) (C:=c-2) (D:=d) (H:=h) _ (by omega)
      constructor <;> first | rfl | (left; rfl) | omega
    by_cases t₁ : 14 ≤ h
    · apply use (B:=b) (C:=c) (D:=d) (H:=h-3) _ (by omega)
      constructor <;> (try unfold rem3) <;> first | rfl | (left; rfl) | omega
    by_cases t₂ : 5 ≤ b ∧ 5 ≤ d
    · apply use (B:=b-2) (C:=c) (D:=d-2) (H:=h) _ (by omega)
      constructor <;> (try unfold rem3) <;> first | rfl | (left; rfl) | omega
    by_cases t₃ : 2*a+b+4 ≤ d
    · apply use (B:=b) (C:=c) (D:=d-3) (H:=h) _ (by omega)
      constructor <;> (try unfold rem3) <;> first | rfl | (left; rfl) | omega
    apply box <;> omega

theorem recursion (a b c d h : Nat) (small : a ≤ 8) (cap : 2*a+b-d ≤ 16)
    (r : rem3 a b d h = 2) : label a b c d h = true ↔
    ¬ ∃ p ∈ picks, allowed a b c d h p ∧ follow a b c d h p = true := by
  have hx := local_rule a b c d h small
  have e : ¬16 < 2*a+b-d := by omega
  simp only [ok,r,bne_self_eq_false,decide_eq_false e,Bool.false_or,beq_iff_eq] at hx
  rw [hx]
  simp only [Bool.not_eq_true', ← Bool.not_eq_true, List.any_eq_true, good,
    Bool.and_eq_true, decide_eq_true_eq]

/-- The entire downward-closed part needed for the obstruction and its first moves. -/
theorem formula (a b c d h : Nat) (small : a ≤ 8) (cap : 2*a+b-d ≤ 16)
    (r : rem3 a b d h = 2) :
    losing (board a b c d h) ↔ label a b c d h = true := by
  induction eq : total (board a b c d h) using Nat.strongRecOn generalizing a b c d h with
  | ind n ih =>
    have follower {p : Pick} (hp : p ∈ picks) (m : allowed a b c d h p) :
        losing (after a b c d h p) ↔ follow a b c d h p = true := by
      have pv := mem_picks.mp hp
      have ht := (move pv m).2.2.2.2.2.2.2.2
      rw [← residue a b c d h] at r
      unfold after at ht ⊢
      unfold follow
      unfold Pick.valid at pv
      unfold allowed at m
      apply ih _ _ _ _ _ _ _ _ _ _ rfl
      · omega
      · omega
      · omega
      · rw [← residue _ _ (c+p.j-p.k)]
        omega
    rw [losing,recursion a b c d h small cap r]
    constructor
    · rintro loss ⟨p,hm,m,hp⟩
      exact loss _ (move (mem_picks.mp hm) m) ((follower hm m).mpr hp)
    · intro no y t hy
      obtain ⟨p,hm,m,rfl⟩ := complete t
      exact no ⟨p,hm,m,(follower hm m).mp hy⟩

end Six.Tail
