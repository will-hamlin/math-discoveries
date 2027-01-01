import Four
import Uniform

/-! Even if the least period is part of the promise, the start has no computable bound. -/
namespace TwoChains
open Nat.Partrec (Code)
noncomputable section

variable {M m n b p : ℕ} {R : Cross}

def Period3 (R : Cross) (b p : ℕ) :=
  0 < p ∧ ∀ m ≥ b, ∀ n, grundy R m n = 3 ↔ grundy R (m+p) (n+p) = 3

def LeastFour (R : Cross) :=
  ∀ p, (∃ b, Period3 R b p) ↔ 0 < p ∧ p % 4 = 0

theorem free3 (m n : ℕ) : grundy separate m n = 3 ↔ n = m+3-2*(m%4) := by
  have h : Agrees separate (4*m+4) m := by
    intro i l j
    exact iff_of_false (by simp [separate]) (fun g => by have := g.1;omega)
  rw [three (by omega) h,threeAt,if_pos (by omega)]

theorem cut3 (e : M % 4 = 0) (m n : ℕ) :
    grundy (wall M) m n = 3 ↔ n = threeAt M m :=
  three e (by unfold Agrees;simp)

theorem free_period3 (b p : ℕ) :
    Period3 separate b p ↔ 0 < p ∧ p % 4 = 0 := by
  constructor
  · rintro ⟨hp,h⟩
    have u := h (4*b) (by omega) (4*b+3)
    rw [free3,free3] at u
    omega
  · rintro ⟨hp,e⟩
    refine ⟨hp,fun m _ n => ?_⟩
    rw [free3,free3]
    omega

theorem cut_period3 (e : M % 4 = 0) (b p : ℕ) :
    Period3 (wall M) b p ↔ 0 < p ∧ p % 4 = 0 ∧ M ≤ b := by
  constructor
  · rintro ⟨hp,h⟩
    refine ⟨hp,?_,?_⟩
    · let x := 4*b+4*M
      have u := h x (by unfold x;omega) (x+3)
      have v := h (x+1) (by unfold x;omega) (x+4)
      have l : M ≤ x := by unfold x;omega
      have r : x % 4 = 0 := by unfold x;omega
      rw [cut3 e,cut3 e,threeAt,threeAt,if_neg (by omega),if_neg (show ¬ x+p < M by omega)] at u
      rw [cut3 e,cut3 e,threeAt,threeAt,if_neg (by omega),if_neg (show ¬ x+1+p < M by omega)] at v
      split_ifs at u v <;> omega
    · by_contra bad
      have u := h (M-1) (by omega) (M-4)
      rw [cut3 e,cut3 e] at u
      unfold threeAt at u
      split_ifs at u <;> omega
  · rintro ⟨hp,d,l⟩
    refine ⟨hp,fun m a n => ?_⟩
    rw [cut3 e,cut3 e]
    unfold threeAt
    split_ifs <;> omega

theorem four_promise (e : Code) :
    Valid (instanceFor e) ∧ Many (instanceFor e) 3 ∧ LeastFour (instanceFor e) := by
  by_cases h : halts e
  · obtain ⟨t,_,_,eq⟩ := yes h
    rw [eq]
    have d : (4*t)%4=0 := by omega
    refine ⟨wall_valid _,?_,?_⟩
    · intro N
      refine ⟨4*t+4*N,by omega,4*t+4*N+3,by omega,(cut3 d _ _).mpr ?_⟩
      rw [threeAt,if_neg (by omega),if_pos (by omega)]
    · intro p
      constructor
      · rintro ⟨b,hb⟩
        obtain ⟨l,r,_⟩ := (cut_period3 d b p).mp hb
        exact ⟨l,r⟩
      · rintro ⟨l,r⟩
        exact ⟨4*t,(cut_period3 d _ _).mpr ⟨l,r,le_rfl⟩⟩
  rw [no h]
  refine ⟨separate_valid,?_,?_⟩
  · intro N
    exact ⟨4*N,by omega,4*N+3,by omega,(free3 _ _).mpr (by omega)⟩
  · intro p
    simp only [free_period3,exists_const]

theorem no_bound_four : ¬ ∃ B : Code → ℕ, Computable B ∧
    ∀ e, ∃ p, Period3 (instanceFor e) (B e) p := by
  rintro ⟨B,hB,ok⟩
  apply no_bound
  refine ⟨B,hB,fun e => ?_⟩
  by_cases h : halts e
  · obtain ⟨t,_,_,eq⟩ := yes h
    obtain ⟨p,hp⟩ := ok e
    rw [eq,cut_period3 (by omega)] at hp
    rw [eq,wall_onset (by omega)]
    exact hp.2.2
  rw [no h]
  exact ⟨2,(plain_period _ _).mpr (by decide)⟩

end
end TwoChains
