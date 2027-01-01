import Team

namespace Longest.Rules

def printedBound (d : Int) := 2*d^2 + 4*d

def printedClaim (r : Rules) (t d : Int) (n : Nat) :=
  t ≥ r.c+2 → d=t-r.c → printedBound d ≤ (n : Int) →
    ∀ q, 0 ≤ q → q < t → ¬r.Team (club t d q) (start n) 0

theorem team_start (n : Nat) : start n = row n 0 0 0 := by
  funext u
  unfold start row dot
  grind

theorem sixteen (k : Nat) (hk : 1 ≤ k) :
    let r : Rules := ⟨4,k,by decide,hk⟩
    r.Team (club 6 2 1) (start 16) 0 ∧ ¬r.printedClaim 6 2 16 := by
  intro r
  have eq : r.c = 4 := rfl
  have h := r.rates
  have u : r.Team (club 6 2 1) (start 16) 0 := by
    rw [team_start,whole_play (j := 3) (by decide) (by omega) (by omega) (by omega)]
    unfold club
    decide
  exact ⟨u,fun v => v (by omega) (by omega) (by decide) 1 (by decide) (by decide) u⟩

theorem arbitrarily_high (r : Rules) {d : Int} (l : 2 ≤ d) (c : 2*d+3 ≤ r.c) :
    let n := (d*r.base).toNat
    r.Team (club (r.c+d) d 0) (start n) 0 ∧ ¬r.printedClaim (r.c+d) d n := by
  intro n
  have h := r.rates
  have lo := Int.mul_le_mul_of_nonneg_left (show 2*d+4 ≤ r.base by omega)
    (show 0 ≤ d by omega)
  have pos := Int.mul_nonneg (show 0 ≤ d by omega) (show 0 ≤ r.base by omega)
  have eq : (n : Int) = d*r.base := by unfold n;omega
  have bd : printedBound d ≤ (n : Int) := by
    rw [eq,show printedBound d = d*(2*d+4) by unfold printedBound;grind]
    exact lo
  have u : r.Team (club (r.c+d) d 0) (start n) 0 := by
    rw [team_start,whole_play (j := d) (by omega) (by omega) (by omega) (by omega)]
    unfold club
    rw [(Int.ediv_eq_iff_of_pos (show 0 < d by omega)).mpr
      (show 0*d ≤ d-1 ∧ d-1 < 0*d+d by rw [Int.zero_mul];omega),Int.zero_emod]
  exact ⟨u,fun v => v (by omega) (by omega) bd 0 (by decide) (by omega) u⟩

theorem unbounded (d : Int) (l : 2 ≤ d) (B k : Nat) (hk : 1 ≤ k) :
    ∃ (r : Rules) (n : Nat), r.k = k ∧ B ≤ n ∧ ¬r.printedClaim (r.c+d) d n := by
  let r : Rules := ⟨2*d+3+B,k,by omega,hk⟩
  have e : r.c = 2*d+3+B := rfl
  have h := r.rates
  have a := Int.mul_le_mul_of_nonneg_right (show 1 ≤ d by omega)
    (show 0 ≤ r.base by omega)
  rw [Int.one_mul] at a
  exact ⟨r,(d*r.base).toNat,rfl,by omega,(arbitrarily_high r l (by omega)).2⟩

end Longest.Rules
