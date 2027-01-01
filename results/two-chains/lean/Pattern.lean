import Board

/-! For an even cutoff M the one-label exchanges neighboring lengths
before M, then always adds one. The zero-label stops at M. -/
namespace TwoChains
noncomputable section
def wall (M : ℕ) : Cross := fun i j => M ≤ i ∧ j ≤ M
def separate : Cross := fun _ _ => False
def swap (m : ℕ) := if m % 2 = 1 then m-1 else m+1
def answer (M m : ℕ) := if m < M then swap m else m+1

variable {M i j m n p t : ℕ} {R : Cross}

theorem wall_valid (M : ℕ) : Valid (wall M) := by
  unfold Valid wall; intros; omega

theorem separate_valid : Valid separate := by unfold Valid separate; tauto

def Agrees (R : Cross) (M m : ℕ) :=
  ∀ i < m, ∀ j, R i j ↔ wall M i j

theorem Agrees.before (h : Agrees R M m) (l : i < m) : Agrees R M i :=
  fun _ b => h _ (lt_trans b l)

theorem zero {m n : ℕ} (h : Agrees R M m) : grundy R m n = 0 ↔ n = min m M := by
  by_cases e : n = min m M
  · refine iff_of_true ?_ e
    by_contra bad
    obtain ⟨u,v,(⟨l,b,ev⟩|⟨l,eu⟩),g⟩ := smaller (show 0 < grundy R m n by omega)
    · subst v
      have u0 := (zero (n := n) (h.before l)).mp g
      rw [h _ l,wall] at b
      omega
    · subst u
      have v0 := (zero (n := v) h).mp g
      omega
  refine iff_of_false (fun g => no_same (R := R) (m := m) (n := n) ?_) e
  rw [g]
  rcases lt_or_gt_of_ne e with l | l
  · have nm : n < m := by omega
    have c : ¬R n n := by rw [h _ nm,wall];omega
    exact ⟨n,n,.inl ⟨nm,c,rfl⟩,(zero (h.before nm)).mpr (by omega)⟩
  · exact ⟨m,min m M,.inr ⟨l,rfl⟩,(zero h).mpr rfl⟩
termination_by m+n
decreasing_by all_goals omega

theorem answer_inj (b : M % 2 = 0) (lt : i < m) : answer M i ≠ answer M m := by
  unfold answer swap; split_ifs <;> omega

theorem not_zero (b : M % 2 = 0) : answer M m ≠ min m M := by
  unfold answer swap; split_ifs <;> omega

theorem previous (b : M % 2 = 0) (l : n < answer M m) (z : n ≠ min m M) :
    ∃ i < m, ¬wall M i n ∧ n = answer M i := by
  by_cases e : n < M ∧ n%2 = 0
  · refine ⟨n+1,?_⟩
    unfold wall answer swap at *
    split_ifs at * <;> omega
  · refine ⟨n-1,?_⟩
    unfold wall answer swap at *
    split_ifs at * <;> omega

theorem one {m n : ℕ} (b : M % 2 = 0) (h : Agrees R M m) :
    grundy R m n = 1 ↔ n = answer M m := by
  by_cases e : n = answer M m
  · refine iff_of_true ?_ e
    have v0 := zero (n := n) h
    have z := not_zero (m := m) b
    by_contra bad
    obtain ⟨u,v,(⟨l,_,ev⟩|⟨l,eu⟩),g⟩ := smaller (show 1 < grundy R m n by omega)
    · subst v
      have eq := (one (n := n) b (h.before l)).mp g
      exact answer_inj b l (eq.symm.trans e)
    · subst u
      have eq := (one (n := v) b h).mp g
      omega
  refine iff_of_false (fun g => no_same (R := R) (m := m) (n := n) ?_) e
  rw [g]
  rcases lt_or_gt_of_ne e with l | l
  · have z : n ≠ min m M := fun u => by have := (zero h).mpr u; omega
    obtain ⟨i,im,a,f⟩ := previous b l z
    exact ⟨i,n,.inl ⟨im,mt (h _ im _).mp a,rfl⟩,(one b (h.before im)).mpr f⟩
  · exact ⟨m,answer M m,.inr ⟨l,rfl⟩,(one b h).mpr rfl⟩
termination_by m+n
decreasing_by all_goals omega

theorem plain (m n : ℕ) : grundy separate m n = 1 ↔ n = swap m := by
  have h : Agrees separate (2*m+2) m := by
    intro i l j
    exact iff_of_false (by simp [separate]) (fun g => by have := g.1;omega)
  rw [one (by omega) h, answer, if_pos (by omega)]

theorem gated (b : M % 2 = 0) (m n : ℕ) : grundy (wall M) m n = 1 ↔ n = answer M m :=
  one b (by unfold Agrees; simp)

end
end TwoChains
