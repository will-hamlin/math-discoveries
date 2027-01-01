import Rules

/-! The full interval in Askgaard's Example 1. Within a block of z+w
positions, rotate by w. The two parts are both nonempty. -/
namespace Mex.Rotation
variable {z w i k b : ℕ}

def rot (z w n : ℕ) := if n%(z+w) < z then n+w else n-z

theorem flip (pz : 0 < z) (pw : 0 < w) (i : ℕ) :
    rot w z (rot z w i) = i := by
  have m := Nat.mod_lt i (show 0 < z+w by omega)
  have l := Nat.mod_le i (z+w)
  unfold rot
  rw [Nat.add_comm w z]
  by_cases h : i%(z+w) < z
  · rw [if_pos h,← Nat.mod_add_mod i (z+w) w,
      Nat.mod_eq_of_lt (by omega : i%(z+w)+w < z+w),if_neg (by omega)]
    omega
  have e : (i-z)%(z+w) = i%(z+w)-z := by
    have g := Nat.mod_add_div i (z+w)
    have q : i-z = (i%(z+w)-z)+(z+w)*(i/(z+w)) := by omega
    rw [q,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega : i%(z+w)-z < z+w)]
  rw [if_neg h,e,if_pos (by omega)]
  omega

def game (pz : 0 < z) (pw : 0 < w) : Nim z w 1 0 where
  val := rot z w
  ban _ d := -(z:ℤ) < d ∧ d < (w:ℤ)
  low := pz
  high := pw
  pos := by decide
  cycle _ _ := Iff.rfl
  limits _ _ h := h
  unique := Function.LeftInverse.injective (g := rot w z) (flip pz pw)
  legal n _ := by
    have := Nat.mod_le n (z+w)
    unfold rot
    split <;> omega
  greedy n _ y lt empty := by
    have v := flip pw pz y
    have l : n < rot w z y := by
      rcases lt_trichotomy (rot w z y) n with l | e | h
      · exact False.elim (empty _ l v)
      · rw [e] at v;omega
      exact h
    have bound : rot w z y ≤ y+z := by unfold rot;split <;> omega
    have r : rot z w n ≤ n+w := by unfold rot;split <;> omega
    omega

theorem exact (pz : 0 < z) (pw : 0 < w) : (game pz pw).exactBand :=
  ⟨⟨0,by change -(z:ℤ) < 1-z ∧ 1-(z:ℤ) < w;omega⟩,
    ⟨0,by change -(z:ℤ) < w-1 ∧ (w:ℤ)-1 < w;omega⟩⟩

theorem edge (pz : 0 < z) (pw : 0 < w) (n : ℕ) :
    rot z w n = n+w ∧ rot z w (n+1) ≠ n+1+w ↔ n%(z+w) = z-1 := by
  unfold rot
  have h := Nat.mod_lt n (show 0 < z+w by omega)
  by_cases c : n%(z+w) < z
  · rw [if_pos c, ← Nat.mod_add_mod n (z+w) 1,
      Nat.mod_eq_of_lt (by omega : n%(z+w)+1 < z+w)]
    split <;> omega
  rw [if_neg c]
  split <;> omega

theorem mandatory (pz : 0 < z) (pw : 0 < w) (h : (game pz pw).additive b k) :
    z+w ∣ k := by
  let t := b*(z+w)+(z-1)
  have bt : b ≤ t := by
    have := Nat.le_mul_of_pos_right b (by omega : 0 < z+w)
    unfold t
    omega
  have eq : t%(z+w)=z-1 := by
    unfold t
    rw [Nat.add_comm,phase_mul,Nat.mod_eq_of_lt (by omega : z-1 < z+w)]
  have a := (edge pz pw t).mpr eq
  have u : rot z w (t+k) = rot z w t+k := h _ bt
  have v : rot z w (t+1+k) = rot z w (t+1)+k := h (t+1) (by omega)
  rw [show t+1+k=t+k+1 by omega] at v
  have c := (edge pz pw (t+k)).mp (by omega)
  obtain ⟨i,e⟩ := shift_by (show t ≤ t+k by omega) (eq.trans c.symm)
  exact dvd_of_mul_left_eq i (Nat.add_left_cancel e).symm

end Mex.Rotation
