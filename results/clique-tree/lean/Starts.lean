import Corridor

/-! Arithmetic form of the winning openings. All room numbers in the
congruences below are one-based, including those counted from the right. -/
namespace Rooms.Path
noncomputable section

variable {n m a b : Nat}

theorem endpoint (hm : 0 < m) (d : Nat) :
    (d+1) % (m+1) = m ↔ arm m d = 1 := by
  have h := Nat.mod_lt d (show 0 < m+1 by omega)
  rw [Nat.add_mod d 1 (m+1),Nat.mod_eq_of_lt (show 1 < m+1 by omega)]
  unfold arm
  by_cases he : d % (m+1) = m
  · rw [he,Nat.mod_self]
    omega
  · rw [Nat.mod_eq_of_lt (show d % (m+1) + 1 < m+1 by omega)]
    omega

theorem obstruction (hm : 0 < m) (ha : (a+1) % (m+1) = m) (b : Nat) :
    (a+1+b) % (m+1) = m-1 ↔ arm m b = 0 := by
  have h := Nat.mod_lt b (show 0 < m+1 by omega)
  rw [Nat.add_mod (a+1) b (m+1),ha]
  unfold arm
  by_cases hb : b % (m+1) = 0
  · rw [hb,Nat.add_zero,Nat.mod_eq_of_lt (show m < m+1 by omega)]
    omega
  · rw [Nat.mod_eq_sub_mod (show m + b % (m+1) ≥ m+1 by omega)]
    rw [Nat.mod_eq_of_lt (show m + b % (m+1) - (m+1) < m+1 by omega)]
    omega

theorem minimum (hm : 0 < m) (a b : Nat) :
    min (arm m a) (arm m b) = 1 ↔
      (a+1+b) % (m+1) ≠ m-1 ∧ ((a+1) % (m+1) = m ∨ (b+1) % (m+1) = m) := by
  by_cases ha : (a+1) % (m+1) = m
  · have hu := (endpoint hm a).mp ha
    rw [ne_eq,obstruction hm ha]
    omega
  · by_cases hb : (b+1) % (m+1) = m
    · have hu := (endpoint hm b).mp hb
      rw [show a+1+b = b+1+a by omega,ne_eq,obstruction hm hb]
      omega
    · rw [endpoint hm a] at ha
      rw [endpoint hm b] at hb
      rw [endpoint hm a,endpoint hm b]
      omega

/-- Count m rooms from either end, then every (m+1)st room.
Discard all starts if the length has residue m-1. -/
theorem all_starts (r : Fin n) (i : Fin m) :
    Losing (path n) (start r i) ↔
      n % (m+1) ≠ m-1 ∧
        ((r.val+1) % (m+1) = m ∨ (n-r.val) % (m+1) = m) := by
  rw [path_open,minimum (Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt)]
  rw [show r.val+1+(n-1-r.val) = n by omega,show n-1-r.val+1 = n-r.val by omega]

/-- A winning first turn exists precisely for these widths. -/
theorem winner (n m : Nat) (hm : 0 < m) :
    First (path n) m ↔ m ≤ n ∧ n % (m+1) ≠ m-1 := by
  constructor
  · rintro ⟨r,i,h⟩
    obtain ⟨he,ha⟩ := (all_starts r i).mp h
    have := Nat.mod_le (r.val+1) (m+1)
    have := Nat.mod_le (n-r.val) (m+1)
    exact ⟨by omega,he⟩
  · rintro ⟨hn,he⟩
    let r : Fin n := ⟨m-1,by omega⟩
    refine ⟨r,⟨0,hm⟩,(all_starts _ _).mpr ⟨he,Or.inl ?_⟩⟩
    rw [show r.val+1=m by change m-1+1=m; omega]
    exact Nat.mod_eq_of_lt (by omega)

end
end Rooms.Path
