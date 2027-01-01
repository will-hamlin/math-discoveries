import Pattern

namespace TwoChains
noncomputable section

variable {M b p : ℕ} {R : Cross}

/-- The one-label version of additive periodicity, expressed on actual game values. -/
def Repeats (R : Cross) (b p : ℕ) :=
  0 < p ∧ ∀ m ≥ b, ∀ n, grundy R m n = 1 ↔ grundy R (m+p) (n+p) = 1

def Onset (R : Cross) (b : ℕ) := ∃ p, Repeats R b p
def ConstantShift (R : Cross) := ∃ b, Repeats R b 1

/-- An unbounded set of D-lengths witnesses infinitely many different positions. -/
def Many (R : Cross) (k : ℕ) :=
  ∀ N, ∃ m ≥ N, ∃ n ≥ N, grundy R m n = k

theorem distinct (R : Cross) {m n i j : ℕ} (l : n < j) :
    position R m n ≠ position R i j := by
  intro eq
  have a : Sum.inr n ∈ position R i j := d_mem.mpr l
  rw [← eq,d_mem] at a
  exact Nat.lt_irrefl _ a

theorem plain_period (b p : ℕ) : Repeats separate b p ↔ 0 < p ∧ p % 2 = 0 := by
  constructor
  · rintro ⟨hp,h⟩
    have u := h (2*b) (by omega) (2*b+1)
    rw [plain,plain] at u
    unfold swap at u
    split_ifs at u <;> omega
  · rintro ⟨hp,e⟩
    refine ⟨hp,fun m _ n => ?_⟩
    rw [plain,plain]
    unfold swap
    split_ifs <;> omega

theorem exact_onset (e : M % 2 = 0) (b p : ℕ) :
    Repeats (wall M) b p ↔ 0 < p ∧ M ≤ b := by
  constructor
  · rintro ⟨hp,h⟩
    refine ⟨hp,?_⟩
    by_contra bad
    have u := h (M-1) (by omega) (M-2)
    rw [gated e,gated e] at u
    unfold answer swap at u
    split_ifs at u <;> omega
  · rintro ⟨hp,l⟩
    refine ⟨hp,fun m a n => ?_⟩
    rw [gated e,gated e,answer,answer,if_neg (by omega),if_neg (by omega)]
    omega

theorem wall_onset (e : M % 2 = 0) : Onset (wall M) b ↔ M ≤ b := by
  constructor
  · rintro ⟨p,h⟩
    exact ((exact_onset e b p).mp h).2
  · intro l
    exact ⟨1,(exact_onset e b 1).mpr ⟨by decide,l⟩⟩

theorem unbounded (n : ℕ) : ∃ R, Valid R ∧ Many R 1 ∧
    (∃ b, Repeats R b 2) ∧ ∀ b, Onset R b → n < b := by
  let M := 2*n+2
  have e : M % 2 = 0 := by unfold M;omega
  refine ⟨wall M,wall_valid M,?_,⟨M,(exact_onset e _ _).mpr ⟨by decide,le_rfl⟩⟩,?_⟩
  · intro N
    refine ⟨M+N,by omega,M+N+1,by omega,(gated e _ _).mpr ?_⟩
    rw [answer,if_neg (by omega)]
  · intro b h
    have := (wall_onset e).mp h
    unfold M at *;omega

theorem plain_many : Many separate 1 := by
  intro N
  refine ⟨2*N,by omega,2*N+1,by omega,(plain _ _).mpr ?_⟩
  rw [swap,if_neg (by omega)]

theorem wall_many (e : M % 2 = 0) : Many (wall M) 1 := by
  intro N
  refine ⟨M+N,by omega,M+N+1,by omega,(gated e _ _).mpr ?_⟩
  rw [answer,if_neg (by omega)]

theorem plain_zero (m n : ℕ) : grundy separate m n = 0 ↔ n = m := by
  have h : Agrees separate m m := by
    intro i l j
    exact iff_of_false (by simp [separate]) (fun g => by have := g.1;omega)
  rw [zero h,min_self]

theorem finite_zero (M : ℕ) : ¬ Many (wall M) 0 := by
  intro h
  obtain ⟨m,l,n,b,k⟩ := h (M+1)
  have a : Agrees (wall M) M m := by unfold Agrees; simp
  have := (zero a).mp k
  omega

theorem plain_zero_many : Many separate 0 :=
  fun N => ⟨N,le_rfl,N,le_rfl,(plain_zero _ _).mpr rfl⟩

/-- No finite rectangle of the input determines whether period one
will eventually work. All cross relations agree there. -/
theorem finite_information (n : ℕ) :
    ∃ R, Valid R ∧ (∀ i ≤ n, ∀ j, R i j ↔ separate i j) ∧
      (∀ m ≤ n, ∀ j, grundy R m j = 1 ↔ grundy separate m j = 1) ∧
      ConstantShift R ∧ ¬ConstantShift separate := by
  let M := 2*n+2
  have e : M % 2 = 0 := by unfold M;omega
  refine ⟨wall M,wall_valid _,?_,?_,⟨M,(exact_onset e _ _).mpr ⟨by decide,le_rfl⟩⟩,?_⟩
  · intro i l j
    exact iff_of_false (fun a => by have := a.1;unfold M at *;omega) (by simp [separate])
  · intro m l j
    rw [gated e,plain,answer,if_pos (show m < M by unfold M;omega)]
  · rintro ⟨b,h⟩
    have := (plain_period b 1).mp h
    omega

end
end TwoChains
