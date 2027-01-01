import Clock

/-! Prefer an even reply length to any odd one. Among even replies
prefer the smaller length and among odd replies the larger one. -/
namespace Pass
open Seven.Clock
set_option maxHeartbeats 1600000

def better (a b : Nat) : Nat :=
  if a%2=0 then
    if b%2=0 then min a b else a
  else if b%2=0 then b else max a b

theorem better_iff (a b c : Nat) :
    better a b = c ↔
    (a%2=0 ∧ (b%2=1 ∨ a≤b) ∧ c=a) ∨
    (b%2=0 ∧ (a%2=1 ∨ b≤a) ∧ c=b) ∨
    (a%2=1 ∧ b%2=1 ∧ c=max a b) := by
  unfold better
  split <;> split <;> omega

theorem same_plus (a b : Nat) : better (a+2) (b+2) = better a b + 2 := by
  simp only [better, Nat.add_mod_right]
  split <;> split <;> omega

theorem even_member (a b : Nat) (e : better a b % 2=0) :
    better a b=a ∧ a%2=0 ∨ better a b=b ∧ b%2=0 := by
  have := (better_iff _ _ _).mp (Eq.refl (better a b))
  omega

theorem better_even (a b : Nat) (e : a%2=0) :
    better a b % 2=0 ∧ better a b ≤ a := by
  unfold better; split <;> split <;> omega

theorem eo {a b : Nat} (u : a%2=0) (v : b%2=1) : better a b=a := by
  unfold better; simp [u,v]
theorem oe {a b : Nat} (u : a%2=1) (v : b%2=0) : better a b=b := by
  unfold better; simp [u,v]
theorem oo {a b : Nat} (u : a%2=1) (v : b%2=1) : better a b=max a b := by
  unfold better; simp [u,v]
theorem ee {a b : Nat} (u : a%2=0) (v : b%2=0) : better a b=min a b := by
  unfold better; simp [u,v]

theorem opposed {a b : Nat} (h : a%2=0) : (better a b+1)%2=1 := by
  have := better_even a b h; omega

theorem left_even {p u a : Nat} (ha : a=better p u+1) (ea : a%2=0) :
    p%2=1 ∧ u%2=1 ∧ a=max p u+1 := by
  have := (better_iff _ _ _).mp (Eq.refl (better p u))
  omega

theorem left_odd {p u a : Nat} (ha : a=better p u+1) (ea : a%2=1) :
    (p%2=0 ∧ (u%2=1 ∨ p≤u) ∧ a=p+1) ∨
    (u%2=0 ∧ (p%2=1 ∨ u≤p) ∧ a=u+1) := by
  have := (better_iff _ _ _).mp (Eq.refl (better p u))
  omega

theorem step (p u v a b c d : Nat)
    (ha : a=better p u+1) (hb : b=better a v+1)
    (hc : c=better b (u+2)+1) (hd : d=better c (v+2)+1)
    (bridge : v%2=0 → (p%2=1 ∧ p<v) ∨ (u%2=0 ∧ u≤v)) :
    d=b+2 ∧ better c d=better a b+2 ∧ (a%2=0 → c=a+2) := by
  by_cases ea : a%2=0
  · obtain ⟨ep,eu,a0⟩ := left_even ha ea
    have bo : b%2=1 := by rw [hb]; exact opposed ea
    rw [oo bo (show (u+2)%2=1 by omega)] at hc
    have ac : c=a+2 := by
      by_cases ev : v%2=0
      · rw [ee ea ev] at hb
        have := bridge ev
        omega
      · rw [eo ea (by omega)] at hb
        omega
    rw [ac,same_plus,show better a v + 2 + 1 = b + 2 by omega] at hd
    rw [ac,hd,same_plus]
    simp
  · have ao : a%2=1 := by omega
    have z := left_odd ha ao
    by_cases ev : v%2=0
    · have t := bridge ev
      have eu : u%2=0 := by omega
      rw [oe ao ev] at hb
      have bo : b%2=1 := by omega
      rw [oe bo (show (u+2)%2=0 by omega)] at hc
      have co : c%2=1 := by omega
      rw [oe co (show (v+2)%2=0 by omega)] at hd
      have do' : d%2=1 := by omega
      rw [oo co do',oo ao bo]
      omega
    · have vo : v%2=1 := by omega
      rw [oo ao vo] at hb
      have be : b%2=0 := by omega
      have cz : c%2=1 ∧ a+2≤c ∧ c≤b+1 := by
        by_cases eu : u%2=0
        · rw [ee be (show (u+2)%2=0 by omega)] at hc
          omega
        · rw [eo be (show (u+2)%2=1 by omega)] at hc
          omega
      rw [oo cz.1 (show (v+2)%2=1 by omega)] at hd
      have db : d=b+2 := by omega
      rw [oe cz.1 (show d%2=0 by omega),oe ao be]
      omega

end Pass
