import Fixed

/-! Ordinary, colored and marked rows all detach an ordinary Kayles row.
The main results will use a short certificate for the ordinary path only. -/
namespace BluePins
open StarKayles

abbrev K := value 0
abbrev All (_ : Nat) : Prop := True

def Cuts (A : Nat → Prop) (f : Nat → Nat) (n z : Nat) : Prop :=
  ∃ i j d, A i ∧ (d=1 ∨ d=2) ∧ i+j+d=n ∧ (f i ^^^ K j)=z

theorem ordinary_of (ok : Correct value 0) (n : Nat) :
    Mex (Cuts All K n) (K n) := by
  have e : accepts value 0 n = Cuts All K n := by
    funext z
    apply propext
    constructor
    · rintro (⟨r,h,_⟩|⟨r,j,h,t,f⟩|⟨i,j,d,h,t,f⟩)
      · omega
      · have a : r=0 := by omega
        subst r
        exact ⟨0,j,1,trivial,.inl rfl,by omega,f⟩
      · exact ⟨i,j,d,trivial,h,t,f⟩
    · rintro ⟨i,j,d,_,h,t,f⟩
      exact .inr (.inr ⟨i,j,d,h,t,f⟩)
  rw [←e]
  exact ok 0 n (.inl (by decide))

theorem K_lt (n : Nat) : K n < 16 := Nat.lt_of_le_of_lt (path_bound n) (by decide)

/-- A detached ordinary row only changes the four lowest binary digits. -/
theorem translate (b x y : Nat) (hy : y<16) :
    ((16*b+x) ^^^ y) = 16*b + (x ^^^ y) := by
  have D (a : Nat) : (a ^^^ y)/16 = a/16 := by
    have e := @Nat.xor_div_two_pow a y 4
    change (a ^^^ y)/16 = a/16 ^^^ y/16 at e
    rw [e,Nat.div_eq_of_lt hy,Nat.xor_zero]
  have R (a : Nat) : (a ^^^ y)%16 = a%16 ^^^ y%16 := @Nat.xor_mod_two_pow a y 4
  have t := R (16*b+x)
  rw [show (16*b+x)%16=x%16 by omega,←R x] at t
  have u := D (16*b+x)
  have v := D x
  omega

theorem small {x y : Nat} (hx : x<16) (hy : y<16) : x ^^^ y < 16 :=
  @Nat.xor_lt_two_pow x y 4 hx hy

theorem no_period {f : Nat → Nat}
    (unbounded : ∀ b, ∃ n, b<f n) {a p : Nat} (hp : 0<p) :
    ¬(∀ n, a≤n → f (n+p) = f n) := by
  intro h
  have finite (m : Nat) : ∃ B, ∀ n, n<m → f n≤B := by
    induction m with
    | zero => exact ⟨0,by intro n e; omega⟩
    | succ m ih =>
      obtain ⟨B,hh⟩ := ih
      refine ⟨max B (f m),?_⟩
      intro n e
      by_cases u : n=m
      · subst n; omega
      · have := hh n (by omega)
        omega
  obtain ⟨B,hB⟩ := finite (a+p)
  have bound (n : Nat) : f n ≤ B := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases e : n<a+p
      · exact hB n e
      · have l := h (n-p) (by omega)
        rw [show n-p+p=n by omega] at l
        rw [l]
        exact ih _ (by omega)
  obtain ⟨n,e⟩ := unbounded B
  exact Nat.not_lt_of_le (bound n) e

end BluePins
