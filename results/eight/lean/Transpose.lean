import Rules

/-! Transpose a periodic exclusion relation. On removing a finite prefix the
inverse permutation is again a greedy sequence, with the two bounds reversed.
Any additive period of the inverse is an additive period of the original tail. -/
namespace Mex.Nim
open Function
noncomputable section
variable {p z w L y n b k : ℕ} (a : Nim z w p L)

theorem surj : Surjective a.val := by
  intro y
  by_contra miss
  have h : a.fresh (a.start+y+z+1) y := fun i _ e => miss ⟨i,e⟩
  have := a.fresh_low (by omega) h
  omega

def inv := invFun a.val

theorem in_val (n : ℕ) : a.inv (a.val n) = n := leftInverse_invFun a.unique n
theorem val_in (n : ℕ) : a.val (a.inv n) = n := rightInverse_invFun a.surj n

def dual (n : ℕ) (d : ℤ) := a.ban (((n:ℤ)+d) % (p:ℤ)).toNat (-d)

theorem dual_shift (n : ℕ) (d : ℤ) : a.dual (n+p) d ↔ a.dual n d := by
  rw [dual,dual,Int.natCast_add,show (n:ℤ)+p+d=n+d+p by omega,Int.add_emod_right]

theorem dual_cell (n y : ℕ) : a.dual n ((y:ℤ)-n) ↔ a.ban y ((n:ℤ)-y) := by
  rw [dual,show (n:ℤ)+(y-n)=y by omega, show -((y:ℤ)-n)=(n:ℤ)-y by omega,
    ← Int.natCast_emod,Int.toNat_natCast]
  exact a.same_ban (Nat.mod_mod _ _) _

theorem late (b : a.start ≤ n) (h : n ≤ a.val y) : L ≤ y := by
  by_contra l
  have := (a.base b).2.2 y (by omega)
  omega

def transpose : Nim w z p a.start where
  val := a.inv
  ban := a.dual
  low := a.high
  high := a.low
  pos := a.pos
  cycle := a.dual_shift
  limits n d h := by
    have := a.limits _ (-d) h
    omega
  unique := fun i j h => by rw [← a.val_in i,h,a.val_in]
  legal n hn := by
    rw [a.dual_cell]
    have e := a.val_in n
    have h := a.legal _ (a.late hn e.ge)
    rwa [e] at h
  greedy n hn y lt empty := by
    rw [a.dual_cell]
    have late : n < a.val y := by
      rcases lt_trichotomy (a.val y) n with l | e | r
      · exact False.elim (empty _ l (a.in_val y))
      · have := a.in_val y;rw [e] at this;omega
      exact r
    apply a.greedy _ (a.late hn late.le) _ late
    intro i hi e
    have := a.in_val i
    rw [e] at this
    omega

theorem transpose_band (h : a.exactBand) : a.transpose.exactBand := by
  have move (d : ℤ) (n : ℕ) (u : a.ban n d) : ∃ j, a.dual j (-d) := by
    let m := n+d.natAbs*p
    have b : a.ban m d := (a.same_ban (phase_mul p n d.natAbs) d).mpr u
    have g := Nat.le_mul_of_pos_right d.natAbs a.pos
    have l : 0 ≤ (m:ℤ)+d := by unfold m;omega
    let j := ((m:ℤ)+d).toNat
    have e : (j:ℤ) = m+d := Int.toNat_of_nonneg l
    have v := (a.dual_cell j m)
    rw [show (j:ℤ)-m=d by omega,show (m:ℤ)-j= -d by omega] at v
    exact ⟨j,v.mpr b⟩
  obtain ⟨⟨n,lo⟩,⟨j,hi⟩⟩ := h
  constructor
  · rw [show 1-(w:ℤ) = -((w:ℤ)-1) by omega]
    exact move _ j hi
  · rw [show (z:ℤ)-1 = -(1-(z:ℤ)) by omega]
    exact move _ n lo

theorem pull_back (h : a.transpose.additive b k) :
    a.additive (a.start+b+z) k := by
  intro n l
  have lo := (a.limits_val (show a.start ≤ n by omega)).1
  have e : a.inv (a.val n + k) = a.inv (a.val n) + k := h _ (by omega)
  rw [a.in_val] at e
  rw [← e,a.val_in]

end
end Mex.Nim
