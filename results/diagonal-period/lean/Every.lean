import Late
namespace Lines
set_option maxHeartbeats 1800000

/-- Once x+T lies on the blue-limited side, compare against the
backward extension of that side's pattern. -/
theorem tail_test {k m x T : Nat} {S : Rules} (f : Family k S)
    (v : 2*(k+1) ∣ T) (a : m≤x+T) :
    P S (x+T,x+T+m) ↔ k+1 ∣ (x+m)/2 := by
  obtain ⟨j,rfl⟩ := v
  have t : H (x+2*(k+1)*j,x+2*(k+1)*j+m)=(x+m)/2+(k+1)*j := by
    rw [Nat.mul_assoc] at a ⊢
    simp only [H];omega
  rw [result f,t]
  exact (Nat.dvd_add_iff_left (Nat.dvd_mul_right _ _)).symm

/-- t is the last multiple before the crossing. -/
theorem off_grid {k m N T t : Nat} {S : Rules} (f : Family k S)
    (a : k+1 ∣ t) (b : t<m) (c : m<t+(k+1)) :
    Diag S m N T ↔ 0<T ∧ 2*(k+1) ∣ T ∧ t≤N ∧ (t+1<m → t<N) := by
  have hk := f.pos
  constructor
  · intro g
    have v := necessary_period f g
    have z := Nat.le_of_dvd g.1 v
    have u (h : t+1<m) : t<N := by
      apply Classical.byContradiction;intro q
      have p := g.2 t (by omega)
      rw [tail_test f v (by omega),result f,show H (t,t+m)=t by simp only [H];omega] at p
      exact separate (p.mp a) a (by omega) (by omega)
    refine ⟨g.1,v,?_,u⟩
    apply Classical.byContradiction;intro q
    have e : m=t+1 := by omega
    have p := g.2 (t-1) (by omega)
    rw [tail_test f v (by omega),show (t-1+m)/2=t by omega,result f] at p
    exact separate a (p.mpr a) (by simp only [H];omega) (by simp only [H];omega)
  · rintro ⟨u,v,l,r⟩
    have z := Nat.le_of_dvd u v
    refine ⟨u,?_⟩
    intro x h
    rw [tail_test f v (by omega),result f]
    by_cases w : m≤x
    · rw [show H (x,x+m)=(x+m)/2 by simp only [H];omega]
    rw [show H (x,x+m)=x by simp only [H];omega]
    by_cases j : x=t
    · rw [show (x+m)/2=x by omega]
    constructor
    · intro h;exact False.elim (separate h a (by omega) (by omega))
    · intro h;exact False.elim (separate h a (by omega) (by omega))

/-- Earliest nonnegative starting index, including both sides of
the crossing. Natural subtraction truncates at zero. -/
def onset (k m : Nat) :=
  let r := m%(k+1)
  if r=0 then m-k else if r=1 then m-1 else m-r+1

theorem all_diagonals {k : Nat} {S : Rules} (f : Family k S) (m N T : Nat) :
    Diag S m N T ↔ 0<T ∧ 2*(k+1) ∣ T ∧ onset k m≤N := by
  have a := Nat.mod_add_div m (k+1)
  have b := Nat.mod_lt m (show 0<k+1 by omega)
  by_cases q : m%(k+1)=0
  · rw [diagonal f (Nat.dvd_of_mod_eq_zero q)]
    simp only [onset,q,if_true]
    omega
  · rw [off_grid f (Nat.dvd_mul_right (k+1) (m/(k+1))) (by omega) (by omega)]
    simp only [onset,if_neg q]
    split <;> omega

theorem every_offset (m N T : Nat) :
    Diag [(1,2)] m N T ↔ 0<T ∧ 4 ∣ T ∧ m-1≤N := by
  rw [all_diagonals single]
  simp only [onset]
  split
  · omega
  · split <;> omega

end Lines
